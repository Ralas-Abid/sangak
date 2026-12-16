#!/usr/bin/env node
'use strict';
/**
 * ====================================================================
 *  GATE — single-port multi-protocol proxy gateway (hardened edition)
 * ====================================================================
 *  Requirements : Node.js >= 18 (20+ recommended), `npm i express`
 *  Engines      : sing-box + Xray-core (downloaded & SHA-256 verified)
 *  Layout       : one public TCP port (+ optional UDP port for QUIC
 *                 protocols); everything else is bound to 127.0.0.1.
 *
 *  Process model: a tiny supervisor re-launches the worker with memory
 *  flags and restarts it if it ever dies (crash, OOM-kill, bug).
 *
 *  All settings below can be overridden with environment variables.
 *  Node prefix / names can be edited live from the panel.
 * ====================================================================
 */

const fs = require('fs');
const path = require('path');
const os = require('os');
const net = require('net');
const http = require('http');
const tls = require('tls');
const http2 = require('http2');
const zlib = require('zlib');
const crypto = require('crypto');
const { spawn, spawnSync } = require('child_process');
const { monitorEventLoopDelay } = require('perf_hooks');
let _express = null;
/** Express is loaded lazily so the tiny supervisor process never pays for it. */
const getExpress = () => _express || (_express = require('express'));

// ------------------------------------------------------------------
//  Small helpers
// ------------------------------------------------------------------
const ENV = process.env;
/** first defined, non-empty env var among the given names */
const E = (...names) => { for (const n of names) if (ENV[n] !== undefined && String(ENV[n]).trim() !== '') return String(ENV[n]).trim(); return undefined; };
const envBool = (v, d) => (v === undefined ? d : /^(1|true|yes|on)$/i.test(String(v)));
const envInt = (v, d, min = -Infinity, max = Infinity) => { const n = parseInt(v, 10); return Number.isFinite(n) ? Math.min(max, Math.max(min, n)) : d; };
const clamp = (n, lo, hi) => Math.min(hi, Math.max(lo, n));
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const MB = 1024 * 1024;
const GIB = 1024 * MB;

const onReplit = () => !!(ENV.REPLIT_DEPLOYMENT || ENV.REPL_ID || ENV.REPLIT_DOMAINS || ENV.REPLIT_DEV_DOMAIN);
const onRailway = () => !!(ENV.RAILWAY_PROJECT_ID || ENV.RAILWAY_ENVIRONMENT || ENV.RAILWAY_SERVICE_ID || ENV.RAILWAY_PUBLIC_DOMAIN);
/** Replit / Railway: the platform edge terminates TLS on 443 and forwards plain HTTP to $PORT. */
const onEdgeHost = () => envBool(E('EDGE_TLS'), onReplit() || onRailway());
const platformName = () => (onReplit() ? 'Replit' : onRailway() ? 'Railway' : 'Self-hosted');
const isPlatformHost = (h) => /(^|\.)(up\.railway\.app|replit\.app|replit\.dev)$/.test(String(h || ''));

function normalizeHost(v) {
  let h = String(v || '').trim();
  if (!h) return '';
  h = h.replace(/^[a-z][a-z0-9+.-]*:\/\//i, '').split('/')[0].split('?')[0].split('#')[0];
  if (h.startsWith('[')) return h.slice(0, h.indexOf(']') + 1).toLowerCase();
  if ((h.match(/:/g) || []).length === 1) h = h.split(':')[0];
  return h.toLowerCase();
}
const isIpLiteral = (h) => /^\d{1,3}(\.\d{1,3}){3}$/.test(h) || h.includes(':') || h.startsWith('[');
/** Strict hostname / IP check used before a host name is stored or placed in a link. */
const isSafeHost = (h) => typeof h === 'string' && h.length <= 253 && (/^[a-z0-9]([a-z0-9.-]*[a-z0-9])?$/i.test(h) || /^\[[0-9a-f:.]+\]$/i.test(h) || /^[0-9a-f:]+$/i.test(h));
const UUID_RE = /^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$/i;
const maskSecret = (v) => { v = String(v || ''); return v ? v.slice(0, 4) + '…(' + v.length + ' chars)' : '(empty)'; };
const stripAnsi = (s) => String(s).replace(/\x1b\[[0-9;]*m/g, '');

// ------------------------------------------------------------------
//  Logger (never throws, rate-limited error channel)
// ------------------------------------------------------------------
const C = { reset: '\x1b[0m', dim: '\x1b[2m', cyan: '\x1b[36m', green: '\x1b[32m', yellow: '\x1b[33m', red: '\x1b[31m', blue: '\x1b[38;5;39m', bold: '\x1b[1m' };
class Logger {
  static quiet = false;
  static _w(stream, s) { try { stream.write(s + '\n'); } catch (_) { /* stdout closed: never crash for logging */ } }
  static info(m) { if (!this.quiet) this._w(process.stdout, `${C.cyan}[i] ${m}${C.reset}`); }
  static ok(m) { if (!this.quiet) this._w(process.stdout, `${C.green}[OK] ${m}${C.reset}`); }
  static warn(m) { this._w(process.stdout, `${C.yellow}[!] ${m}${C.reset}`); }
  static error(m) { this._w(process.stderr, `${C.red}[X] ${m}${C.reset}`); }
  static step(m) { if (!this.quiet) this._w(process.stdout, `${C.blue}==> ${m}${C.reset}`); }
  static item(k, v) { if (!this.quiet) this._w(process.stdout, `  ${C.cyan}${String(k).padEnd(18)}:${C.reset} ${v}`); }
  static section(t) { if (!this.quiet) this._w(process.stdout, `\n${C.bold}${C.blue}--- ${t} ---${C.reset}`); }
}
/** Log the same message at most once per `ms` (keeps floods out of the log). */
const _once = new Map();
function logEvery(key, ms, fn) { const n = Date.now(); const l = _once.get(key) || 0; if (n - l >= ms) { _once.set(key, n); if (_once.size > 500) _once.clear(); fn(); } }

// ------------------------------------------------------------------
//  Secure file helpers: private permissions + atomic replace
// ------------------------------------------------------------------
function ensureDir(dir, mode = 0o700) { fs.mkdirSync(dir, { recursive: true, mode }); }
/** write to tmp, fsync-less rename: readers never see a half-written file. Secrets get 0600. */
function writeFileAtomic(file, data, mode = 0o600) {
  const tmp = `${file}.${process.pid}.${crypto.randomBytes(3).toString('hex')}.tmp`;
  try {
    fs.writeFileSync(tmp, data, { mode });
    fs.renameSync(tmp, file);
    try { fs.chmodSync(file, mode); } catch (_) { /* fs without chmod */ }
    return true;
  } catch (err) {
    try { fs.unlinkSync(tmp); } catch (_) { /* ignore */ }
    logEvery('wfa:' + file, 60000, () => Logger.warn(`Could not write ${path.basename(file)}: ${err.message}`));
    return false;
  }
}
function readJson(file, fallback) { try { return JSON.parse(fs.readFileSync(file, 'utf8')); } catch (_) { return fallback; } }

/**
 * Size-capped, async, buffered log writer (2 files max). Replaces the old unbounded synchronous
 * writeSync mirroring that could fill the disk and block the event loop.
 */
class RotatingLog {
  constructor(file, maxBytes = 2 * MB) {
    this.file = file; this.max = maxBytes; this.buf = []; this.size = 0; this.timer = null; this.busy = false;
    try { this.size = fs.statSync(file).size; } catch (_) { this.size = 0; }
  }
  write(chunk) {
    this.buf.push(chunk);
    if (!this.timer) { this.timer = setTimeout(() => this.flush(), 2000); if (this.timer.unref) this.timer.unref(); }
  }
  flush() {
    this.timer = null;
    if (this.busy || !this.buf.length) return;
    const data = Buffer.concat(this.buf.map((b) => (Buffer.isBuffer(b) ? b : Buffer.from(String(b)))));
    this.buf = [];
    if (data.length > 256 * 1024) { /* a burst: keep only the tail */ }
    const out = data.length > 256 * 1024 ? data.subarray(data.length - 256 * 1024) : data;
    try {
      if (this.size + out.length > this.max) { try { fs.renameSync(this.file, this.file + '.1'); } catch (_) { /* ignore */ } this.size = 0; }
    } catch (_) { /* ignore */ }
    this.busy = true;
    fs.appendFile(this.file, out, { mode: 0o600 }, (err) => { this.busy = false; if (!err) this.size += out.length; });
  }
}

// ------------------------------------------------------------------
//  Install-time constants
// ------------------------------------------------------------------
const BRAND = E('BRAND', 'PANEL_BRAND') || 'Gate';
const DEFAULT_NODE_PREFIX = ENV.NODE_PREFIX !== undefined ? ENV.NODE_PREFIX : 'Gate ';   // not trimmed: a trailing space/separator is intentional
const SING_BOX_VERSION = (E('SB_VERSION') || '1.14.4').replace(/^v/i, '');   // >= 1.13.19 contains the untrusted-input allocation fix
const XRAY_VERSION = (E('XRAY_VERSION') || '26.11.9').replace(/^v/i, '');
const CLOUDFLARED_VERSION = (E('CLOUDFLARED_VERSION') || '').replace(/^v/i, ''); // empty => latest

/**
 * Per-install random paths. Predictable, publicly known paths make every server of this software
 * trivially fingerprintable by active probing, so paths are derived from a secret kept in state.json.
 * `LEGACY_PATH_PREFIX` (optional) keeps routing for the path prefix your existing client configs use.
 */
function buildPaths(seed, legacyPrefix) {
  const t = (s) => crypto.createHmac('sha256', seed).update(s).digest('base64url').slice(0, 10);
  const P = (n) => '/' + t('p:' + n);
  const paths = {
    vlessWs: P('ws'), vmessWs: P('vm'), trojanWs: P('tr'),
    vlessHu: P('hu'), vmessHu: P('vmhu'), trojanHu: P('trhu'),
    xhttp: P('xh'), ssWs: P('ss'), xhttpEnc: P('xhe'), wsEnc: P('wse'),
    grpcService: t('p:grpc'), trojanGrpcService: t('p:trgrpc')
  };
  const legacy = {};
  if (legacyPrefix) {
    const L = String(legacyPrefix);
    Object.assign(legacy, {
      vlessWs: L + 'ws', vmessWs: L + 'vmess', trojanWs: L + 'trojan', vlessHu: L + 'httpupgrade',
      vmessHu: L + 'vmess-hu', trojanHu: L + 'trojan-hu', xhttp: L + 'xhttp', ssWs: L + 'ss'
    });
  }
  return { paths, legacy };
}

/** Label used in the traffic meter for every transport. */
const TRAFFIC_KEYS = ['VLESS-WS', 'VMess-WS', 'Trojan-WS', 'VLESS-XHTTP', 'VLESS-XHTTP-Enc', 'VLESS-WS-Enc', 'VLESS-HTTPUpgrade', 'VMess-HTTPUpgrade', 'Trojan-HTTPUpgrade', 'VLESS-gRPC', 'Trojan-gRPC', 'Shadowsocks-WS', 'REALITY', 'XHTTP-REALITY', 'AnyTLS', 'ShadowTLS', 'Shadowsocks', 'SOCKS5', 'HTTP-Proxy', 'Other'];

// ------------------------------------------------------------------
//  Default configuration  (edit here or use env vars)
// ------------------------------------------------------------------
function buildConfig(overrides = {}) {
  const edge = onEdgeHost();
  const cfg = {
    brand: BRAND,
    publicPort: envInt(E('PORT', 'SERVER_PORT', 'SB_PORT'), 8080, 1, 65535),
    // PANEL_AUTH=off removes the login completely: whoever can open the panel URL is the admin. Off by default? No: ON unless you say otherwise.
    panelAuth: !/^(off|false|0|none|no)$/i.test(E('PANEL_AUTH') || 'on'),
    panelPath: (E('PANEL_PATH', 'SUB_PATH') || 'panel').replace(/^\/+|\/+$/g, '') || 'panel',
    dataDirHint: '/data',
    uuid: E('UUID', 'SB_UUID') || '',
    domain: normalizeHost(E('DOMAIN', 'SB_DOMAIN') || ''),
    forceHost: normalizeHost(E('FORCE_HOST', 'CFIP') || ''),
    nodePrefix: DEFAULT_NODE_PREFIX,       // panel-saved value (state.json) wins over this
    allowLocalHostLinks: envBool(E('ALLOW_LOCALHOST_LINKS'), false),
    edge,
    // Plain (non-TLS) VLESS/Trojan/gRPC/XHTTP/HTTPUpgrade carry NO encryption of their own. On a public
    // port they expose every destination to anyone on the path, so they are off unless you opt in
    // (they are always allowed behind a TLS-terminating edge such as Replit/Railway/CDN).
    allowPlaintext: envBool(E('ALLOW_PLAINTEXT'), false),
    blockPrivateDestinations: envBool(E('BLOCK_PRIVATE'), true),   // SSRF guard: VPN users can't reach loopback / LAN / cloud-metadata
    blockSmtp: envBool(E('BLOCK_SMTP'), true),                      // abuse guard (spam through your IP)
    legacyPathPrefix: E('LEGACY_PATH_PREFIX') || '',
    enable: {
      // --- TLS-camouflaged (best against DPI) -----------------------------------------------
      reality: !edge,            // VLESS + REALITY + Vision (TCP)           [sing-box]
      xhttpReality: !edge,       // VLESS + XHTTP + REALITY                  [Xray]
      anytls: false,             // AnyTLS (TLS-in-TLS padding)              [sing-box >= 1.12]
      shadowTls: false,          // ShadowTLS v3 + Shadowsocks-2022          [sing-box]
      // --- QUIC / UDP (needs a public UDP port: self-hosted VPS only) ----------------------
      hysteria2: !edge,          // Hysteria2 + Salamander obfuscation       [sing-box]  (needs the same UDP port open; harmless if it is not)
      tuic: false,               // TUIC v5                                  [sing-box]
      wireguard: false,          //                                          [sing-box]
      // --- WebSocket family (CDN friendly; TLS terminated by gate or by edge) --------------
      vlessWs: true, vmessWs: true, trojanWs: true,
      vlessHttpUpgrade: true, vmessHttpUpgrade: true, trojanHttpUpgrade: true,
      vlessGrpc: true, trojanGrpc: false,
      vlessXhttp: true,          // VLESS + XHTTP (behind TLS edge/CDN)      [Xray]
      vlessEnc: true,            // VLESS Encryption (ML-KEM/X25519, post-quantum) over XHTTP + WS: end-to-end encrypted even through a CDN or plain HTTP  [Xray]
      ssWs: false,               // Shadowsocks over WebSocket               [Xray]
      // --- legacy / utility ----------------------------------------------------------------
      shadowsocks: false, socks: false, httpProxy: false, argo: false
    },
    reality: { target: E('REALITY_TARGET') || 'aws.amazon.com', dest: E('REALITY_DEST') || '', targetPort: envInt(E('REALITY_TARGET_PORT'), 443, 1, 65535), shortId: E('REALITY_SHORT_ID') || '' },
    xhttpReality: { target: E('XHTTP_REALITY_TARGET') || 'www.lovelive-anime.jp', dest: E('XHTTP_REALITY_DEST') || '', targetPort: envInt(E('XHTTP_REALITY_TARGET_PORT'), 443, 1, 65535) },
    anytls: { sni: E('ANYTLS_SNI') || 'www.cloudflare.com' },
    shadowTls: { port: envInt(E('SHADOWTLS_PORT'), 443, 1, 65535), sni: E('SHADOWTLS_SNI') || 'www.nvidia.com', password: E('SHADOWTLS_PASSWORD') || '' },
    shadowsocks: { method: E('SS_METHOD') || '2022-blake3-aes-256-gcm', password: E('SS_PASSWORD') || '' },
    hysteria2: { clientUp: envInt(E('HY2_CLIENT_UP_MBPS'), 0, 0, 100000), clientDown: envInt(E('HY2_CLIENT_DOWN_MBPS'), 0, 0, 100000), obfs: (E('HY2_OBFS') || 'salamander').toLowerCase() === 'gecko' ? 'gecko' : 'salamander', port: envInt(E('HY2_PORT'), 0, 0, 65535), upMbps: envInt(E('HY2_UP_MBPS'), 0, 0, 100000), downMbps: envInt(E('HY2_DOWN_MBPS'), 0, 0, 100000), sni: E('HY2_SNI') || 'www.bing.com', masquerade: E('HY2_MASQUERADE') || 'https://www.bing.com' },
    tuic: { port: envInt(E('TUIC_PORT'), 8443, 1, 65535), congestionController: E('TUIC_CC') || 'bbr', sni: E('TUIC_SNI') || 'www.bing.com' },
    wireguard: { port: envInt(E('WG_PORT'), 51820, 1, 65535), serverIp: E('WG_SERVER_IP') || '10.66.66.1/24', clientIp: E('WG_CLIENT_IP') || '10.66.66.2/32', mtu: 1380 },
    argo: { domain: E('ARGO_DOMAIN') || '', auth: E('ARGO_AUTH') || '', localPort: 8001 },
    socks: { user: '', pass: '' },
    httpProxy: { user: '', pass: '' },
    limits: {
      maxConnections: envInt(E('MAX_CONNECTIONS'), 0, 0, 1000000),      // 0 = derive from RAM / file descriptors
      perIp: edge ? 0 : envInt(E('MAX_CONN_PER_IP'), 400, 0, 100000),    // 0 = off (always off behind an edge: all clients share its IP)
      firstByteMs: envInt(E('FIRST_BYTE_TIMEOUT_MS'), 15000, 1000, 120000),
      idleMs: envInt(E('IDLE_TIMEOUT_MS'), 30 * 60 * 1000, 0, 24 * 3600 * 1000)
    },
    // Stability under heavy DPI (client-facing; edited via env, applied to every subscription at once)
    anti: {
      xmux: envBool(E('XHTTP_XMUX'), true),                                  // carry xmux (bounded connection pool + rotation) in XHTTP links
      fragmentProfiles: envBool(E('FRAGMENT_PROFILES'), true),               // add [frag]/[rec]/[frag+rec] variants of the best TLS nodes to the sing-box subscription
      autoInterval: E('AUTO_INTERVAL') || '3m',                              // how often the client re-tests the curated nodes
      cdnAddresses: String(E('CDN_ADDRESSES') || '').split(/[\s,]+/).map((x) => x.trim()).filter((x) => /^(?=.*[.:])[A-Za-z0-9.:\[\]-]{3,100}$/.test(x)).slice(0, 5)   // Cloudflare "clean IPs" for CDN nodes
    },
    memoryLimitMb: envInt(E('MEMORY_LIMIT_MB'), 0, 0, 1048576),          // 0 = auto-detect (cgroup / host RAM)
    cpuLimitPercent: envInt(E('CPU_LIMIT_PERCENT'), 0, 0, 10000),         // 0 = all cores
    trustProxyHops: envInt(E('TRUST_PROXY_HOPS'), edge ? 1 : 0, 0, 5)     // how many reverse proxies sit in front of the panel
  };

  const merge = (dst, src) => {
    for (const [k, v] of Object.entries(src || {})) {
      if (v === undefined || v === null) continue;
      if (v && typeof v === 'object' && !Array.isArray(v) && dst[k] && typeof dst[k] === 'object') merge(dst[k], v); else dst[k] = v;
    }
  };
  merge(cfg, overrides);

  // ---- environment switches: ENABLE_<NAME>=1|0 -------------------------------------------------
  const sw = {
    ENABLE_REALITY: 'reality', ENABLE_XHTTP_REALITY: 'xhttpReality', ENABLE_ANYTLS: 'anytls', ENABLE_SHADOWTLS: 'shadowTls',
    ENABLE_HYSTERIA2: 'hysteria2', ENABLE_HY2: 'hysteria2', ENABLE_TUIC: 'tuic', ENABLE_WIREGUARD: 'wireguard', ENABLE_WG: 'wireguard',
    ENABLE_VLESS_WS: 'vlessWs', ENABLE_VMESS_WS: 'vmessWs', ENABLE_TROJAN_WS: 'trojanWs', ENABLE_TROJAN: 'trojanWs',
    ENABLE_HTTPUPGRADE: 'vlessHttpUpgrade', ENABLE_VLESS_HTTPUPGRADE: 'vlessHttpUpgrade', ENABLE_VMESS_HTTPUPGRADE: 'vmessHttpUpgrade', ENABLE_TROJAN_HTTPUPGRADE: 'trojanHttpUpgrade',
    ENABLE_VLESS_GRPC: 'vlessGrpc', ENABLE_TROJAN_GRPC: 'trojanGrpc', ENABLE_XHTTP: 'vlessXhttp', ENABLE_VLESS_ENC: 'vlessEnc', ENABLE_SS_WS: 'ssWs',
    ENABLE_SS: 'shadowsocks', ENABLE_SOCKS: 'socks', ENABLE_HTTP_PROXY: 'httpProxy', ENABLE_ARGO: 'argo'
  };
  for (const [k, f] of Object.entries(sw)) if (ENV[k] !== undefined) cfg.enable[f] = envBool(ENV[k], cfg.enable[f]);

  // ---- UDP protocols can never work behind a TCP-only PaaS edge --------------------------------
  if (edge) { for (const f of ['hysteria2', 'tuic', 'wireguard', 'reality', 'xhttpReality', 'anytls', 'shadowTls', 'shadowsocks', 'socks', 'httpProxy']) { if (cfg.enable[f]) { Logger.warn(`"${f}" needs a raw TCP/UDP port; disabled: this deployment sits behind an HTTP-only TLS edge.`); cfg.enable[f] = false; } } }
  if (!cfg.hysteria2.port) cfg.hysteria2.port = cfg.publicPort;   // UDP and TCP port spaces are independent
  if (cfg.enable.hysteria2 && cfg.enable.tuic && cfg.hysteria2.port === cfg.tuic.port) cfg.tuic.port = (cfg.tuic.port % 65535) + 1;
  // SNI routing needs every SNI-routed protocol to use its own name
  const sniOf = { reality: cfg.reality.target, xhttpReality: cfg.xhttpReality.target, anytls: cfg.anytls.sni, shadowTls: cfg.shadowTls.sni };
  const seen = new Map();
  for (const [k, v] of Object.entries(sniOf)) {
    if (!cfg.enable[k]) continue; const n = String(v).toLowerCase();
    if (seen.has(n)) { Logger.warn(`"${k}" and "${seen.get(n)}" use the same SNI (${n}); disabling "${k}". Give each a different target.`); cfg.enable[k] = false; } else seen.set(n, k);
    // Xray's own list of overused REALITY targets that the GFW is known to fingerprint
    if (cfg.enable[k] && /^(www\.apple\.com|www\.icloud\.com|www\.microsoft\.com)$/i.test(n)) Logger.warn(`${k} target "${n}" is heavily used and is flagged as risky for the GFW; choose a less common TLS 1.3 + H2 site near your server.`);
  }

  // ---- host / domain -----------------------------------------------------------------------------
  const replitDomain = () => {
    if (!ENV.REPLIT_DEPLOYMENT) return '';
    const list = String(ENV.REPLIT_DOMAINS || '').split(',').map(normalizeHost).filter(Boolean);
    return list.find((d) => !d.endsWith('.replit.app') && !d.endsWith('.replit.dev')) || list.find((d) => d.endsWith('.replit.app')) || '';
  };
  cfg.domain = cfg.domain || replitDomain() || normalizeHost(ENV.RAILWAY_PUBLIC_DOMAIN) || normalizeHost(ENV.RAILWAY_STATIC_URL) || '';
  cfg.panelToken = E('PANEL_TOKEN') || '';

  cfg.paths = resolvePaths(cfg.dataDirHint);
  return cfg;
}

/** Find a writable data directory (volume / env / local fallbacks). Created with 0700. */
function resolveDataDir(hint) {
  const tryDir = (d) => { try { ensureDir(d); fs.accessSync(d, fs.constants.W_OK); const p = path.join(d, '.w'); fs.writeFileSync(p, '1'); fs.unlinkSync(p); try { fs.chmodSync(d, 0o700); } catch (_) { /* ignore */ } return true; } catch (_) { return false; } };
  const cands = [[E('GATE_DATA_DIR', 'LEGACY_DATA_DIR', 'FILE_PATH'), 'DATA_DIR env'], [ENV.RAILWAY_VOLUME_MOUNT_PATH, 'Railway volume'], [hint, 'default ' + hint], [path.join(process.cwd(), 'gate-data'), './gate-data'], [path.join(os.tmpdir(), 'gate-data'), 'tmp fallback']];
  for (const [dir, source] of cands) if (dir && tryDir(dir)) { resolveDataDir.info = { dir, source }; return dir; }
  const dir = path.join(os.tmpdir(), 'gate-data'); resolveDataDir.info = { dir, source: 'tmp fallback (not writable?)' }; return dir;
}
function resolvePaths(hint) {
  const dataDir = resolveDataDir(hint);
  const exe = (n) => path.join(dataDir, 'bin', n + (os.platform() === 'win32' ? '.exe' : ''));
  return {
    dataDir, stateFile: path.join(dataDir, 'state.json'), authFile: path.join(dataDir, 'auth.json'), trafficFile: path.join(dataDir, 'traffic.json'),
    pidFile: path.join(dataDir, 'engines.pid.json'), crashLog: path.join(dataDir, 'crash.log'), binDir: path.join(dataDir, 'bin'), certDir: path.join(dataDir, 'cert'),
    certPath: path.join(dataDir, 'cert', 'cert.pem'), keyPath: path.join(dataDir, 'cert', 'key.pem'),
    singboxBin: exe('sing-box'), singboxConfig: path.join(dataDir, 'sing-box.json'), singboxLog: path.join(dataDir, 'sing-box.log'),
    xrayBin: exe('xray'), xrayConfig: path.join(dataDir, 'xray.json'), xrayLog: path.join(dataDir, 'xray.log'),
    cloudflaredBin: exe('cloudflared'), cloudflaredLog: path.join(dataDir, 'cloudflared.log')
  };
}

/** Allocate N distinct free loopback ports. All probes stay open together, so no two calls can return the same port. */
function allocatePorts(count) {
  return new Promise((resolve, reject) => {
    const servers = []; const ports = []; let pending = count;
    const done = (err) => { for (const s of servers) { try { s.close(); } catch (_) { /* ignore */ } } err ? reject(err) : resolve(ports); };
    if (count === 0) return resolve([]);
    for (let i = 0; i < count; i++) {
      const s = net.createServer(); servers.push(s); s.unref();
      s.on('error', done);
      s.listen(0, '127.0.0.1', () => { ports[i] = s.address().port; if (--pending === 0) done(); });
    }
  });
}

// ====================================================================
//  Resource governor
// ====================================================================
const readText = (f) => { try { return fs.readFileSync(f, 'utf8'); } catch (_) { return null; } };
const readNum = (f) => { const t = readText(f); if (t === null) return null; const s = t.trim(); if (s === 'max') return Infinity; const n = Number(s); return Number.isFinite(n) ? n : null; };

/** Static detection of the limits this process really lives under (container-aware). */
function detectLimits(cfg) {
  const total = os.totalmem();
  let mem = total;
  const v2 = readNum('/sys/fs/cgroup/memory.max');
  const v1 = readNum('/sys/fs/cgroup/memory/memory.limit_in_bytes');
  for (const v of [v2, v1]) if (v && Number.isFinite(v) && v > 32 * MB && v < 1e15) mem = Math.min(mem, v);
  if (cfg && cfg.memoryLimitMb) mem = Math.min(mem, cfg.memoryLimitMb * MB);

  let cpus = (os.availableParallelism ? os.availableParallelism() : os.cpus().length) || 1;
  const cm = readText('/sys/fs/cgroup/cpu.max');
  if (cm) { const [q, p] = cm.trim().split(/\s+/); if (q !== 'max' && Number(q) > 0 && Number(p) > 0) cpus = Math.min(cpus, Math.max(0.25, Number(q) / Number(p))); }
  else {
    const q = readNum('/sys/fs/cgroup/cpu/cpu.cfs_quota_us'); const p = readNum('/sys/fs/cgroup/cpu/cpu.cfs_period_us');
    if (q && q > 0 && p && p > 0) cpus = Math.min(cpus, Math.max(0.25, q / p));
  }
  if (cfg && cfg.cpuLimitPercent) cpus = Math.min(cpus, Math.max(0.25, cfg.cpuLimitPercent / 100));

  let nofile = 1024;
  const lim = readText('/proc/self/limits');
  if (lim) { const m = /Max open files\s+(\d+|unlimited)/i.exec(lim); if (m) nofile = m[1] === 'unlimited' ? 1048576 : parseInt(m[1], 10); }
  else if (os.platform() === 'win32') nofile = 16384;
  return { memBytes: mem, memMb: Math.floor(mem / MB), cpus, nofile };
}
/** V8 old-space budget for the worker: small enough to leave room for the engines. */
const heapBudgetMb = (memMb) => clamp(Math.floor(memMb * 0.22), 64, 512);

class Resources {
  constructor(cfg) {
    this.cfg = cfg;
    this.limits = detectLimits(cfg);
    this.level = 'ok';            // ok | high | critical
    this.critStreak = 0;
    this.cpuPressure = false;
    this.children = new Map();    // name -> ManagedProcess
    this.trimmers = [];           // callbacks that free caches under pressure
    this.openConns = () => 0;
    this.lastRestart = new Map();
    this.snap = {};
    this._cpu = process.cpuUsage(); this._t = Date.now(); this._childCpu = new Map();
    this.loop = monitorEventLoopDelay({ resolution: 20 }); this.loop.enable();
    this.timer = null;
  }
  /** Environment for the Go engines: soft memory limit + GC pacing + core count. */
  goEnv(nEngines = 1) {
    const memMb = this.limits.memMb;
    const share = Math.max(48, Math.floor((memMb * 0.5) / Math.max(1, nEngines)));
    return {
      GOMEMLIMIT: `${share}MiB`,
      GOGC: memMb < 768 ? '40' : memMb < 2048 ? '70' : '100',
      GOMAXPROCS: String(Math.max(1, Math.ceil(this.limits.cpus)))
    };
  }
  /** Maximum simultaneous inbound connections: bounded by file descriptors and RAM, shrunk under pressure. */
  connectionCap() {
    const L = this.limits;
    const base = this.cfg.limits.maxConnections || clamp(Math.floor(Math.min(L.nofile * 0.4, L.memMb * 8)), 128, 30000);
    let f = this.level === 'critical' ? 0.25 : this.level === 'high' ? 0.6 : 1;
    if (this.cpuPressure) f *= 0.6;
    return Math.max(32, Math.floor(base * f));
  }
  childRssMb(proc) { const pid = proc && proc.pid(); if (!pid) return 0; const t = readText(`/proc/${pid}/status`); const m = t && /VmRSS:\s+(\d+)\s*kB/.exec(t); return m ? Math.round(parseInt(m[1], 10) / 1024) : 0; }
  childCpuTicks(proc) { const pid = proc && proc.pid(); if (!pid) return null; const t = readText(`/proc/${pid}/stat`); if (!t) return null; const f = t.slice(t.lastIndexOf(')') + 2).split(' '); return (parseInt(f[11], 10) || 0) + (parseInt(f[12], 10) || 0); }
  /** Memory that the OOM killer actually counts: cgroup usage minus reclaimable page cache. */
  workingSetBytes(childrenRss) {
    const cur = readNum('/sys/fs/cgroup/memory.current');
    if (cur !== null) { const st = readText('/sys/fs/cgroup/memory.stat'); const m = st && /^inactive_file\s+(\d+)/m.exec(st); return cur - (m ? parseInt(m[1], 10) : 0); }
    const c1 = readNum('/sys/fs/cgroup/memory/memory.usage_in_bytes');
    if (c1 !== null) { const st = readText('/sys/fs/cgroup/memory/memory.stat'); const m = st && /^total_inactive_file\s+(\d+)/m.exec(st); return c1 - (m ? parseInt(m[1], 10) : 0); }
    return process.memoryUsage().rss + childrenRss * MB;
  }
  start() { this.sample(); this.timer = setInterval(() => { try { this.sample(); } catch (e) { logEvery('res', 60000, () => Logger.warn('resource sampler: ' + e.message)); } }, 5000); if (this.timer.unref) this.timer.unref(); }
  sample() {
    const now = Date.now(); const dt = Math.max(1, now - this._t) / 1000;
    const cu = process.cpuUsage(); const nodeCpu = ((cu.user - this._cpu.user) + (cu.system - this._cpu.system)) / 1e6 / dt * 100;
    this._cpu = cu; this._t = now;
    const mu = process.memoryUsage();
    const kids = {}; let kidsRss = 0;
    for (const [name, proc] of this.children) {
      const rss = this.childRssMb(proc); kidsRss += rss;
      const ticks = this.childCpuTicks(proc); let cpu = 0;
      if (ticks !== null) { const prev = this._childCpu.get(name); if (prev && prev.pid === proc.pid()) cpu = Math.max(0, (ticks - prev.ticks) / 100 / dt * 100); this._childCpu.set(name, { pid: proc.pid(), ticks }); }
      kids[name] = { rssMb: rss, cpu: Math.round(cpu), pid: proc.pid() || 0 };
    }
    const ws = this.workingSetBytes(kidsRss);
    const ratio = ws / this.limits.memBytes;
    // hysteresis: climb at 0.78 / 0.90, descend at 0.72 / 0.84
    const prev = this.level;
    if (ratio >= 0.90) this.level = 'critical';
    else if (ratio >= 0.78 && this.level !== 'critical') this.level = 'high';
    else if (this.level === 'critical' && ratio < 0.84) this.level = ratio >= 0.72 ? 'high' : 'ok';
    else if (this.level === 'high' && ratio < 0.72) this.level = 'ok';

    const lag = this.loop.percentile(99) / 1e6; this.loop.reset();
    this.cpuPressure = lag > 250;

    if (this.level !== 'ok' && prev === 'ok') {
      Logger.warn(`Memory pressure ${this.level}: ${(ws / MB).toFixed(0)} / ${this.limits.memMb} MB. Shedding load, trimming caches.`);
    }
    if (this.level !== 'ok') {
      for (const t of this.trimmers) { try { t(); } catch (_) { /* ignore */ } }
      if (typeof global.gc === 'function') { try { global.gc(); } catch (_) { /* ignore */ } }
    }
    // Critical for 15 s: restart the heaviest engine ourselves (clean, quick) instead of waiting for a kernel OOM-kill of everything.
    this.critStreak = this.level === 'critical' ? this.critStreak + 1 : 0;
    if (this.critStreak >= 3) {
      let worst = null; for (const [n, k] of Object.entries(kids)) if (!worst || k.rssMb > kids[worst].rssMb) worst = n;
      if (worst && kids[worst].rssMb > this.limits.memMb * 0.15 && now - (this.lastRestart.get(worst) || 0) > 300000) {
        this.lastRestart.set(worst, now); this.critStreak = 0;
        Logger.warn(`Critical memory: restarting ${worst} (${kids[worst].rssMb} MB) to release memory.`);
        this.children.get(worst).restart('memory pressure').catch(() => {});
      }
    }
    this.snap = {
      level: this.level, memLimitMb: this.limits.memMb, workingSetMb: Math.round(ws / MB), nodeRssMb: Math.round(mu.rss / MB), heapUsedMb: Math.round(mu.heapUsed / MB),
      cpus: this.limits.cpus, nodeCpu: Math.round(nodeCpu), loopLagMs: Math.round(lag), engines: kids,
      loadavg: os.loadavg()[0], conns: { open: this.openConns(), cap: this.connectionCap() }, nofile: this.limits.nofile
    };
  }
  snapshot() { return this.snap; }
}

// ====================================================================
//  Supervisor: keeps the worker alive no matter how it dies
// ====================================================================
function runSupervisor() {
  const paths = resolvePaths('/data');
  const lim = detectLimits({ memoryLimitMb: envInt(E('MEMORY_LIMIT_MB'), 0), cpuLimitPercent: envInt(E('CPU_LIMIT_PERCENT'), 0) });
  const heap = heapBudgetMb(lim.memMb);
  const crash = (msg) => { try { fs.appendFileSync(paths.crashLog, `${new Date().toISOString()} ${msg}\n`, { mode: 0o600 }); } catch (_) { /* ignore */ } };
  let child = null; let stopping = false; let backoff = 1000; let lastBeat = Date.now(); let startedAt = 0; let wdog = null;

  const launch = () => {
    startedAt = Date.now(); lastBeat = startedAt;
    const args = [...process.execArgv, `--max-old-space-size=${heap}`, '--expose-gc', __filename, ...process.argv.slice(2)];
    child = spawn(process.execPath, args, { stdio: ['inherit', 'inherit', 'inherit', 'ipc'], env: { ...ENV, GATE_WORKER: '1' } });
    Logger.info(`Supervisor: worker pid ${child.pid} (heap cap ${heap} MB, container RAM ${lim.memMb} MB, ${lim.cpus.toFixed ? lim.cpus.toFixed(2) : lim.cpus} CPU)`);
    child.on('message', (m) => { if (m && m.t === 'hb') lastBeat = Date.now(); });
    child.on('error', (e) => { Logger.error('Supervisor: cannot start worker: ' + e.message); });
    child.on('exit', (code, sig) => {
      const up = Date.now() - startedAt;
      const hint = sig === 'SIGKILL' ? ' (SIGKILL: almost always the kernel/platform OOM-killer — lower MEMORY_LIMIT_MB or disable protocols)' : '';
      const line = `worker exited code=${code} signal=${sig || '-'} after ${(up / 1000).toFixed(0)}s${hint}`;
      crash(line);
      if (stopping) { process.exit(0); return; }
      Logger.error('Supervisor: ' + line);
      backoff = up > 60000 ? 1000 : Math.min(30000, backoff * 2);
      Logger.warn(`Supervisor: restarting worker in ${(backoff / 1000).toFixed(0)}s`);
      setTimeout(launch, backoff);
    });
  };
  // hang detector: a wedged event loop stops sending heartbeats
  wdog = setInterval(() => {
    if (child && !stopping && Date.now() - lastBeat > 90000 && Date.now() - startedAt > 90000) {
      crash('worker unresponsive for 90s: killing'); Logger.error('Supervisor: worker unresponsive, killing it.');
      try { child.kill('SIGKILL'); } catch (_) { /* ignore */ }
      lastBeat = Date.now();
    }
  }, 15000);
  const stop = (sig) => {
    if (stopping) return; stopping = true; clearInterval(wdog);
    if (!child) return process.exit(0);
    try { child.kill(sig); } catch (_) { /* ignore */ }
    setTimeout(() => { try { child.kill('SIGKILL'); } catch (_) { /* ignore */ } process.exit(0); }, 10000).unref();
  };
  process.on('SIGTERM', () => stop('SIGTERM'));
  process.on('SIGINT', () => stop('SIGINT'));
  process.on('SIGHUP', () => { /* survive a closed terminal */ });
  process.on('uncaughtException', (e) => { crash('supervisor uncaught: ' + (e && e.stack || e)); });
  process.on('unhandledRejection', (e) => { crash('supervisor rejection: ' + (e && e.stack || e)); });
  launch();
}

// ====================================================================
//  Persistent state (state.json) — same file name as before, so an existing UUID / keys survive the upgrade
// ====================================================================
function genKeypair(enc) {
  const kp = crypto.generateKeyPairSync('x25519');
  return {
    priv: kp.privateKey.export({ type: 'pkcs8', format: 'der' }).subarray(-32).toString(enc),
    pub: kp.publicKey.export({ type: 'spki', format: 'der' }).subarray(-32).toString(enc)
  };
}
function x25519Public(privB64, enc = 'base64') {
  try {
    const raw = Buffer.from(String(privB64).trim(), /[-_]/.test(privB64) ? 'base64url' : 'base64');
    if (raw.length !== 32) return null;
    const key = crypto.createPrivateKey({ key: Buffer.concat([Buffer.from('302e020100300506032b656e04220420', 'hex'), raw]), format: 'der', type: 'pkcs8' });
    return crypto.createPublicKey(key).export({ type: 'spki', format: 'der' }).subarray(-32).toString(enc);
  } catch (_) { return null; }
}
const ss2022KeyLen = (m) => (/^2022-blake3-aes-128-gcm$/i.test(m) ? 16 : /^2022-blake3-/i.test(m) ? 32 : 0);
const randId = (n = 16) => crypto.randomBytes(n).toString('base64url');

/** Prefix is shown inside client apps: keep it short, printable, no control/bidi-override characters. */
function sanitizePrefix(v) {
  let s = String(v === undefined || v === null ? '' : v).normalize('NFC');
  s = s.replace(/[\u0000-\u001f\u007f-\u009f\u200e\u200f\u202a-\u202e\u2066-\u2069\ufeff#]/g, '');
  s = s.replace(/\s+/g, ' ').replace(/^ /, '');
  return Array.from(s).slice(0, 40).join('');
}

class StateManager {
  constructor(cfg) {
    this.cfg = cfg; this.paths = cfg.paths;
    this.state = {};
  }
  load() {
    const old = readJson(this.paths.stateFile, {});
    this.state = (old && typeof old === 'object') ? old : {};
    // drop bulky derived data written by older versions
    for (const k of ['links', 'clashYaml', 'singboxJson', 'xrayJson', 'base64Sub']) delete this.state[k];
    const s = this.state; const cfg = this.cfg;

    if (cfg.uuid) {
      if (UUID_RE.test(cfg.uuid)) s.uuid = cfg.uuid.toLowerCase();
      else {
        const h = crypto.createHash('sha256').update(cfg.uuid).digest(); h[6] = (h[6] & 0x0f) | 0x40; h[8] = (h[8] & 0x3f) | 0x80;
        const x = h.subarray(0, 16).toString('hex'); s.uuid = `${x.slice(0, 8)}-${x.slice(8, 12)}-${x.slice(12, 16)}-${x.slice(16, 20)}-${x.slice(20)}`;
        Logger.warn('UUID env value is not a valid UUID; a stable UUID derived from it is used.');
      }
    } else if (!s.uuid || !UUID_RE.test(s.uuid)) s.uuid = crypto.randomUUID();

    if (!s.pathSeed) s.pathSeed = crypto.randomBytes(24).toString('hex');
    if (!s.hy2Obfs) s.hy2Obfs = crypto.randomBytes(12).toString('base64url');
    if (!s.hy2Password) s.hy2Password = crypto.randomBytes(16).toString('base64url');   // no longer reuses the UUID
    if (!s.shadowTlsSsKey) s.shadowTlsSsKey = crypto.randomBytes(32).toString('base64');
    s.shadowTlsPassword = cfg.shadowTls.password || s.shadowTlsPassword || crypto.randomBytes(12).toString('hex');

    // Shadowsocks: AEAD password, or a base64 key of exact length for the 2022 ciphers
    const klen = ss2022KeyLen(cfg.shadowsocks.method);
    if (klen) {
      const okKey = (k) => { try { return /^[A-Za-z0-9+/]+={0,2}$/.test(k) && Buffer.from(k, 'base64').length === klen; } catch (_) { return false; } };
      let pw = cfg.shadowsocks.password || s.shadowsocksPassword || '';
      if (!okKey(pw)) { if (cfg.shadowsocks.password) Logger.warn(`SS_PASSWORD is not a base64 ${klen}-byte key; generated one instead.`); pw = (s.ssKey2022 && okKey(s.ssKey2022) && s.ssKeyLen === klen) ? s.ssKey2022 : crypto.randomBytes(klen).toString('base64'); s.ssKey2022 = pw; s.ssKeyLen = klen; }
      s.shadowsocksPassword = pw;
    } else s.shadowsocksPassword = cfg.shadowsocks.password || (s.shadowsocksPassword && !s.ssKeyLen ? s.shadowsocksPassword : crypto.randomBytes(18).toString('base64url'));

    // REALITY (sing-box): keys are generated here with Node crypto; short id persists
    if (!s.realityPrivateKey || !s.realityPublicKey || x25519Public(s.realityPrivateKey, 'base64url') !== s.realityPublicKey) { const k = genKeypair('base64url'); s.realityPrivateKey = k.priv; s.realityPublicKey = k.pub; }
    s.realityShortId = cfg.reality.shortId || s.realityShortId || crypto.randomBytes(4).toString('hex');
    // XHTTP + REALITY (Xray) gets its own keypair and short id
    if (!s.xrealPrivateKey || !s.xrealPublicKey) { const k = genKeypair('base64url'); s.xrealPrivateKey = k.priv; s.xrealPublicKey = k.pub; }
    s.xrealShortId = s.xrealShortId || crypto.randomBytes(4).toString('hex');

    // WireGuard
    const wgOk = (k) => typeof k === 'string' && Buffer.from(k, 'base64').length === 32;
    if (cfg.enable.wireguard) {
      if (!wgOk(s.wireguardPrivateKey)) { const k = genKeypair('base64'); s.wireguardPrivateKey = k.priv; s.wireguardPublicKey = k.pub; } else s.wireguardPublicKey = x25519Public(s.wireguardPrivateKey) || s.wireguardPublicKey;
      if (!wgOk(s.wireguardClientPrivateKey)) { const k = genKeypair('base64'); s.wireguardClientPrivateKey = k.priv; s.wireguardClientPublicKey = k.pub; } else s.wireguardClientPublicKey = x25519Public(s.wireguardClientPrivateKey) || s.wireguardClientPublicKey;
    }
    // SOCKS / HTTP proxies are never started without credentials (an open proxy on a public port gets abused within hours)
    if (cfg.enable.socks) { cfg.socks.user = cfg.socks.user || E('SOCKS_USER') || s.socksUser || 'u' + randId(5); cfg.socks.pass = cfg.socks.pass || E('SOCKS_PASS') || s.socksPass || randId(18); s.socksUser = cfg.socks.user; s.socksPass = cfg.socks.pass; }
    if (cfg.enable.httpProxy) { cfg.httpProxy.user = cfg.httpProxy.user || E('HTTP_PROXY_USER') || s.httpUser || 'u' + randId(5); cfg.httpProxy.pass = cfg.httpProxy.pass || E('HTTP_PROXY_PASS') || s.httpPass || randId(18); s.httpUser = cfg.httpProxy.user; s.httpPass = cfg.httpProxy.pass; }

    s.nodePrefix = (typeof s.nodePrefix === 'string') ? sanitizePrefix(s.nodePrefix) : sanitizePrefix(cfg.nodePrefix);
    this.save();
    return s;
  }
  /** VLESS Encryption keypair comes from `xray vlessenc` (X25519 authentication; the key exchange is post-quantum either way). */
  ensureVlessEnc(xrayBin) {
    const s = this.state; const ok = (v) => typeof v === 'string' && /^mlkem768x25519plus\.[a-z]+\.[0-9a-z]+\.[A-Za-z0-9_-]{20,}$/.test(v);
    if (ok(s.vlessEncDecryption) && ok(s.vlessEncEncryption)) return true;
    try {
      const r = spawnSync(xrayBin, ['vlessenc'], { encoding: 'utf8', timeout: 20000 });
      const dec = /"decryption":\s*"([^"]+)"/.exec(r.stdout || ''); const encr = /"encryption":\s*"([^"]+)"/.exec(r.stdout || '');
      if (r.status === 0 && dec && encr && ok(dec[1]) && ok(encr[1])) { s.vlessEncDecryption = dec[1]; s.vlessEncEncryption = encr[1]; this.save(); Logger.ok('Generated VLESS Encryption keys.'); return true; }
    } catch (_) { /* fall through */ }
    Logger.warn('Could not generate VLESS Encryption keys (xray vlessenc failed): that protocol is disabled.'); return false;
  }
  get prefix() { return this.state.nodePrefix === undefined ? sanitizePrefix(this.cfg.nodePrefix) : this.state.nodePrefix; }
  setPrefix(v) { this.state.nodePrefix = sanitizePrefix(v); this.save(); return this.state.nodePrefix; }
  rotateUuid() { this.state.uuid = crypto.randomUUID(); this.save(); return this.state.uuid; }
  setPublicHost(h) { if (this.state.publicHost !== h) { this.state.publicHost = h; this.save(); } }
  save() { this.state.updatedAt = new Date().toISOString(); return writeFileAtomic(this.paths.stateFile, JSON.stringify(this.state, null, 2), 0o600); }
}

// ====================================================================
//  Authentication (auth.json, kept in memory — no file read per request)
// ====================================================================
const SESSION_DAYS = 7;
const scryptAsync = (pw, salt) => new Promise((res, rej) => crypto.scrypt(String(pw), String(salt), 64, { N: 16384, r: 8, p: 1, maxmem: 64 * MB }, (e, k) => (e ? rej(e) : res(k.toString('hex')))));
const safeEq = (a, b) => { const x = Buffer.from(String(a)); const y = Buffer.from(String(b)); return x.length === y.length && crypto.timingSafeEqual(x, y); };

class AuthStore {
  constructor(paths, hops, open = false) {
    this.file = paths.authFile; this.hops = hops; this.open = !!open;     // open === login disabled
    this.a = readJson(this.file, {}) || {};
    this.fails = new Map();           // ip -> {count, first}
    this.inflight = 0;
    this.setupKey = E('SETUP_KEY') || '';
  }
  async init() {
    const a = this.a;
    if (ENV.RESET_PANEL_PASSWORD === 'true') { delete a.hash; delete a.salt; a.epoch = (a.epoch || 0) + 1; Logger.warn('Panel password reset: open the panel to create a new one, then remove RESET_PANEL_PASSWORD.'); }
    if (!a.secret) a.secret = crypto.randomBytes(32).toString('hex');
    if (!Number.isInteger(a.epoch)) a.epoch = 1;
    const tok = E('SUB_TOKEN'); if (tok) a.subToken = tok;
    if (!a.subToken) a.subToken = crypto.randomBytes(24).toString('base64url');
    const pw = ENV.PANEL_PASSWORD || '';
    if (pw && ENV.RESET_PANEL_PASSWORD !== 'true') {
      if (pw.length < 10) Logger.warn('PANEL_PASSWORD is shorter than 10 characters: ignored.');
      else if (!(a.hash && a.salt && safeEq(await scryptAsync(pw, a.salt), a.hash))) { a.salt = crypto.randomBytes(16).toString('hex'); a.hash = await scryptAsync(pw, a.salt); Logger.info('Panel password set from PANEL_PASSWORD.'); }
    }
    if (!a.hash && !this.setupKey && !this.open) {
      // Without this, whoever opens the panel URL first would own the server.
      this.setupKey = crypto.randomBytes(9).toString('base64url');
      Logger.warn(`FIRST-RUN SETUP KEY (needed to create the panel password): ${this.setupKey}`);
    }
    this.save();
  }
  save() { writeFileAtomic(this.file, JSON.stringify(this.a, null, 2), 0o600); }
  get hasPassword() { return !!(this.a.hash && this.a.salt); }
  get subToken() { return this.a.subToken; }
  async setPassword(pw) { this.a.salt = crypto.randomBytes(16).toString('hex'); this.a.hash = await scryptAsync(pw, this.a.salt); this.a.epoch++; this.a.secret = crypto.randomBytes(32).toString('hex'); this.save(); }
  async checkPassword(pw) { if (!this.hasPassword) return false; return safeEq(await scryptAsync(String(pw).slice(0, 1024), this.a.salt), this.a.hash); }
  rotateSubToken() { this.a.subToken = crypto.randomBytes(24).toString('base64url'); this.save(); return this.a.subToken; }
  logoutAll() { this.a.epoch++; this.save(); }

  // ---- sessions: exp.epoch.hmac ----
  sign(v) { return crypto.createHmac('sha256', this.a.secret).update(v).digest('hex'); }
  cookieValue() { const exp = Date.now() + SESSION_DAYS * 86400000; const body = `${exp}.${this.a.epoch}`; return `${body}.${this.sign(body)}`; }
  hasSession(req) {
    if (this.open) return true;                      // login disabled: every visitor is the admin
    if (!this.hasPassword) return false;
    const m = /(?:^|;\s*)gate_session=([^;]+)/.exec(req.headers.cookie || ''); if (!m) return false;
    const p = decodeURIComponent(m[1]).split('.'); if (p.length !== 3) return false;
    if (Number(p[0]) < Date.now() || Number(p[1]) !== this.a.epoch) return false;
    return safeEq(p[2], this.sign(`${p[0]}.${p[1]}`));
  }
  setCookie(req, res) { res.setHeader('Set-Cookie', `gate_session=${this.cookieValue()}; Path=/; HttpOnly; SameSite=Strict; Max-Age=${SESSION_DAYS * 86400}${this.isHttps(req) ? '; Secure' : ''}`); }
  clearCookie(res) { res.setHeader('Set-Cookie', 'gate_session=; Path=/; HttpOnly; SameSite=Strict; Max-Age=0'); }
  isHttps(req) { return !!(req.socket && req.socket.encrypted) || (this.hops > 0 && String(req.headers['x-forwarded-proto'] || '').split(',')[0].trim() === 'https'); }

  // ---- client address & brute-force limiter ----
  ip(req) {
    let ip = (req.socket && req.socket.remoteAddress) || '';
    if (this.hops > 0) { const parts = String(req.headers['x-forwarded-for'] || '').split(',').map((x) => x.trim()).filter(Boolean); const i = parts.length - this.hops; if (i >= 0 && parts[i]) ip = parts[i]; }
    return ip.replace(/^::ffff:/, '').slice(0, 64);
  }
  blocked(ip) { const r = this.fails.get(ip); return !!r && r.count >= 8 && Date.now() - r.first < 15 * 60000; }
  fail(ip) {
    const r = this.fails.get(ip);
    if (!r || Date.now() - r.first > 15 * 60000) this.fails.set(ip, { count: 1, first: Date.now() }); else r.count++;
    if (this.fails.size > 5000) this.purge();
  }
  ok(ip) { this.fails.delete(ip); }
  purge() { const n = Date.now(); for (const [k, v] of this.fails) if (n - v.first > 15 * 60000) this.fails.delete(k); if (this.fails.size > 5000) this.fails.clear(); }
  /** limits concurrent scrypt jobs so password guessing can't starve the machine */
  async guarded(fn) { if (this.inflight >= 3) { const e = new Error('busy'); e.busy = true; throw e; } this.inflight++; try { return await fn(); } finally { this.inflight--; } }
}

// ====================================================================
//  Engine binaries: streamed download, SHA-256 verified, atomic install
// ====================================================================
const { Readable } = require('stream');
const { pipeline } = require('stream/promises');
const UA = 'Mozilla/5.0 (compatible; gate/2.0)';
const STRICT_VERIFY = envBool(E('STRICT_VERIFY'), false);   // true => refuse any binary whose digest can't be checked

function archName() {
  const a = os.arch();
  if (a === 'x64') return { sb: 'amd64', xray: '64', cf: 'amd64' };
  if (a === 'arm64') return { sb: 'arm64', xray: 'arm64-v8a', cf: 'arm64' };
  throw new Error(`unsupported CPU architecture: ${a}`);
}

async function download(url, dest, maxBytes = 200 * MB) {
  const res = await fetch(url, { redirect: 'follow', headers: { 'user-agent': UA }, signal: AbortSignal.timeout(180000) });
  if (!res.ok || !res.body) throw new Error(`HTTP ${res.status} for ${url}`);
  const hash = crypto.createHash('sha256'); let n = 0;
  const src = Readable.fromWeb(res.body);
  src.on('data', (b) => { n += b.length; if (n > maxBytes) src.destroy(new Error('download too large')); hash.update(b); });
  await pipeline(src, fs.createWriteStream(dest, { mode: 0o600 }));
  return hash.digest('hex');
}

/** SHA-256 values GitHub publishes for every release asset (parsed from the public release page: no API rate limit). */
async function releaseDigests(repo, tag) {
  try {
    const r = await fetch(`https://github.com/${repo}/releases/expanded_assets/${tag}`, { headers: { 'user-agent': UA }, signal: AbortSignal.timeout(20000) });
    if (!r.ok) return {};
    const html = await r.text(); const out = {}; const re = /digest for ([^"]+)"[^>]*?value="sha256:([0-9a-f]{64})"/g; let m;
    while ((m = re.exec(html))) out[m[1]] = m[2];
    return out;
  } catch (_) { return {}; }
}
async function expectedDigest(repo, tag, asset, dgstUrl) {
  const d = await releaseDigests(repo, tag); if (d[asset]) return d[asset];
  if (dgstUrl) { try { const r = await fetch(dgstUrl, { headers: { 'user-agent': UA }, signal: AbortSignal.timeout(20000) }); if (r.ok) { const m = /SHA2?-?256[^=]*=\s*([0-9a-f]{64})/i.exec(await r.text()); if (m) return m[1].toLowerCase(); } } catch (_) { /* fall through */ } }
  return null;
}

/** Minimal streaming tar.gz reader: writes the first entry whose basename matches `want`. */
function extractTarGz(archive, want, dest) {
  return new Promise((resolve, reject) => {
    const gz = zlib.createGunzip(); const input = fs.createReadStream(archive);
    let hdr = Buffer.alloc(0); let state = 'header'; let remain = 0; let pad = 0; let out = null; let found = false;
    const fail = (e) => { try { input.destroy(); gz.destroy(); if (out) out.destroy(); } catch (_) { /* ignore */ } reject(e); };
    gz.on('data', (chunk) => {
      let buf = chunk;
      while (buf.length && !found) {
        if (state === 'header') {
          hdr = Buffer.concat([hdr, buf]); buf = Buffer.alloc(0);
          if (hdr.length < 512) break;
          const h = hdr.subarray(0, 512); buf = hdr.subarray(512); hdr = Buffer.alloc(0);
          if (h.every((b) => b === 0)) continue;
          const name = (h.toString('utf8', 345, 500).replace(/\0.*$/, '') + '/' + h.toString('utf8', 0, 100).replace(/\0.*$/, '')).replace(/^\//, '');
          const size = parseInt(h.toString('ascii', 124, 136).replace(/\0.*$/, '').trim() || '0', 8); const type = String.fromCharCode(h[156] || 48);
          remain = size; pad = (512 - (size % 512)) % 512;
          if ((type === '0' || type === '\0') && name.split('/').pop() === want) { out = fs.createWriteStream(dest, { mode: 0o700 }); out.on('error', fail); out.once('close', () => { input.destroy(); gz.destroy(); resolve(); }); state = 'copy'; } else state = 'skip';
          if (remain === 0) state = pad ? 'pad' : 'header';
        } else if (state === 'copy' || state === 'skip') {
          const take = Math.min(remain, buf.length);
          if (state === 'copy') out.write(buf.subarray(0, take));
          remain -= take; buf = buf.subarray(take);
          if (remain === 0) {
            if (state === 'copy') { found = true; out.end(); return; }
            state = pad ? 'pad' : 'header';
          }
        } else if (state === 'pad') {
          const take = Math.min(pad, buf.length); pad -= take; buf = buf.subarray(take); if (pad === 0) state = 'header';
        }
      }
    });
    gz.on('error', fail); input.on('error', fail);
    gz.on('end', () => { if (!found) reject(new Error(`${want} not found in archive`)); });
    input.pipe(gz);
  });
}
function extractFromZip(zipPath, wantNames) {
  const buf = fs.readFileSync(zipPath); let eocd = -1;
  for (let i = buf.length - 22; i >= Math.max(0, buf.length - 65557); i--) if (buf.readUInt32LE(i) === 0x06054b50) { eocd = i; break; }
  if (eocd < 0) throw new Error('zip: end of central directory not found');
  const count = buf.readUInt16LE(eocd + 10); let off = buf.readUInt32LE(eocd + 16);
  for (let k = 0; k < count; k++) {
    if (buf.readUInt32LE(off) !== 0x02014b50) throw new Error('zip: bad central directory');
    const method = buf.readUInt16LE(off + 10); const crc = buf.readUInt32LE(off + 16) >>> 0; const csize = buf.readUInt32LE(off + 20); const usize = buf.readUInt32LE(off + 24);
    const nlen = buf.readUInt16LE(off + 28); const elen = buf.readUInt16LE(off + 30); const clen = buf.readUInt16LE(off + 32); const lho = buf.readUInt32LE(off + 42);
    const name = buf.toString('utf8', off + 46, off + 46 + nlen); off += 46 + nlen + elen + clen;
    const base = name.split('/').pop(); if (!wantNames.includes(base)) continue;
    const start = lho + 30 + buf.readUInt16LE(lho + 26) + buf.readUInt16LE(lho + 28); const raw = buf.subarray(start, start + csize);
    const data = method === 0 ? Buffer.from(raw) : method === 8 ? zlib.inflateRawSync(raw) : null;
    if (!data) throw new Error('zip: unsupported compression ' + method);
    if (data.length !== usize) throw new Error('zip: size mismatch');
    if (typeof zlib.crc32 === 'function' && (zlib.crc32(data) >>> 0) !== crc) throw new Error('zip: CRC mismatch');
    return data;
  }
  return null;
}

function probeVersion(bin, re) {
  try { const r = spawnSync(bin, ['version'], { encoding: 'utf8', timeout: 15000 }); const m = re.exec(r.stdout || ''); return r.status === 0 && m ? m[1] : null; } catch (_) { return null; }
}

class BinaryManager {
  constructor(cfg) { this.cfg = cfg; this.paths = cfg.paths; ensureDir(this.paths.binDir); ensureDir(this.paths.certDir); }

  /** Common install path: download -> verify digest -> extract -> atomic rename. Returns true if a runnable binary exists afterwards. */
  async _install({ label, repo, tag, asset, url, dest, extract, versionRe, want, dgstUrl, probe }) {
    const have = probe();
    if (have && (!want || have === want)) { Logger.ok(`${label} ${have} ready.`); return true; }
    if (have) Logger.info(`${label} ${have} installed, ${want} wanted: updating.`);
    for (let attempt = 1; attempt <= 3; attempt++) {
      const archive = path.join(this.paths.binDir, `${asset}.${Date.now()}.part`); const tmp = dest + '.new';
      try {
        Logger.step(`Downloading ${label} ${want || 'latest'} (attempt ${attempt})...`);
        const actual = await download(url, archive);
        const expected = await expectedDigest(repo, tag, asset, dgstUrl);
        if (expected) { if (expected !== actual) throw new Error('SHA-256 mismatch: refusing to install'); Logger.ok(`${label} archive SHA-256 verified.`); }
        else if (STRICT_VERIFY) throw new Error('no published digest and STRICT_VERIFY=true');
        else Logger.warn(`${label}: no published SHA-256 available, integrity not verified (set STRICT_VERIFY=true to refuse).`);
        await extract(archive, tmp);
        fs.chmodSync(tmp, 0o755); fs.renameSync(tmp, dest);
        if (!probe()) throw new Error('downloaded binary does not run');
        Logger.ok(`${label} installed.`); return true;
      } catch (err) {
        Logger.warn(`${label} install attempt ${attempt}/3 failed: ${err.message}`);
        await sleep(2000 * attempt);
      } finally { for (const f of [archive, tmp]) { try { fs.unlinkSync(f); } catch (_) { /* ignore */ } } }
    }
    if (probe()) { Logger.warn(`${label}: update failed, continuing with the installed version.`); return true; }
    return false;
  }

  async ensureSingBox() {
    if (os.platform() !== 'linux') { Logger.error('Only Linux is supported for the engine binaries.'); return false; }
    const a = archName(); const ver = SING_BOX_VERSION; const bin = this.paths.singboxBin;
    const asset = `sing-box-${ver}-linux-${a.sb}.tar.gz`;
    return this._install({
      label: 'sing-box', repo: 'SagerNet/sing-box', tag: `v${ver}`, asset, want: ver, dest: bin,
      url: E('SB_URL') || `https://github.com/SagerNet/sing-box/releases/download/v${ver}/${asset}`,
      extract: (arc, out) => extractTarGz(arc, 'sing-box', out),
      probe: () => (fs.existsSync(bin) ? probeVersion(bin, /sing-box version (\S+)/) : null)
    });
  }
  async ensureXray() {
    if (os.platform() !== 'linux') return false;
    const a = archName(); const ver = XRAY_VERSION; const bin = this.paths.xrayBin; const asset = `Xray-linux-${a.xray}.zip`;
    const url = E('XRAY_URL') || `https://github.com/XTLS/Xray-core/releases/download/v${ver}/${asset}`;
    return this._install({
      label: 'Xray-core', repo: 'XTLS/Xray-core', tag: `v${ver}`, asset, want: ver, dest: bin, url, dgstUrl: url + '.dgst',
      extract: async (arc, out) => { const d = extractFromZip(arc, ['xray']); if (!d) throw new Error('xray not found in archive'); fs.writeFileSync(out, d, { mode: 0o700 }); },
      probe: () => (fs.existsSync(bin) ? probeVersion(bin, /Xray\s+v?(\d+\.\d+\.\d+)/) : null)
    });
  }
  async ensureCloudflared() {
    if (os.platform() !== 'linux') return false;
    const a = archName(); const asset = `cloudflared-linux-${a.cf}`; const bin = this.paths.cloudflaredBin;
    let tag = CLOUDFLARED_VERSION;
    if (!tag) { try { const r = await fetch('https://github.com/cloudflare/cloudflared/releases/latest', { redirect: 'manual', headers: { 'user-agent': UA }, signal: AbortSignal.timeout(15000) }); const m = /\/tag\/([^/?#]+)/.exec(r.headers.get('location') || ''); tag = m ? m[1] : ''; } catch (_) { /* ignore */ } }
    if (!tag) { if (fs.existsSync(bin)) return true; Logger.warn('cloudflared: cannot determine the version to install.'); return false; }
    return this._install({
      label: 'cloudflared', repo: 'cloudflare/cloudflared', tag, asset, want: null, dest: bin,
      url: `https://github.com/cloudflare/cloudflared/releases/download/${tag}/${asset}`,
      extract: async (arc, out) => fs.copyFileSync(arc, out),
      probe: () => { try { if (!fs.existsSync(bin)) return null; const r = spawnSync(bin, ['--version'], { encoding: 'utf8', timeout: 15000 }); return r.status === 0 ? 'ok' : null; } catch (_) { return null; } }
    });
  }
}

// ====================================================================
//  Self-signed TLS certificate (ECDSA P-256, SAN, 10 years) — clients PIN it, so it must never change by surprise
// ====================================================================
function der(tag, ...children) {
  const content = Buffer.concat(children); const n = content.length; let len;
  if (n < 128) len = Buffer.from([n]); else if (n < 256) len = Buffer.from([0x81, n]); else if (n < 65536) len = Buffer.from([0x82, n >> 8, n & 255]); else len = Buffer.from([0x83, n >> 16, (n >> 8) & 255, n & 255]);
  return Buffer.concat([Buffer.from([tag]), len, content]);
}
const dSeq = (...c) => der(0x30, ...c);
const dSet = (...c) => der(0x31, ...c);
function dOid(dotted) {
  const p = dotted.split('.').map(Number); const bytes = [p[0] * 40 + p[1]];
  for (const v0 of p.slice(2)) { let v = v0; const st = [v & 127]; v >>= 7; while (v > 0) { st.unshift((v & 127) | 128); v >>= 7; } bytes.push(...st); }
  return der(0x06, Buffer.from(bytes));
}
const dTime = (d) => { const z = (n) => String(n).padStart(2, '0'); return der(0x17, Buffer.from(String(d.getUTCFullYear()).slice(2) + z(d.getUTCMonth() + 1) + z(d.getUTCDate()) + z(d.getUTCHours()) + z(d.getUTCMinutes()) + z(d.getUTCSeconds()) + 'Z', 'ascii')); };

function generateCert(commonName, altNames = []) {
  const { privateKey, publicKey } = crypto.generateKeyPairSync('ec', { namedCurve: 'P-256' });
  const spki = publicKey.export({ type: 'spki', format: 'der' });
  const sigAlg = dSeq(dOid('1.2.840.10045.4.3.2'));                              // ecdsa-with-SHA256
  const name = dSeq(dSet(dSeq(dOid('2.5.4.3'), der(0x0c, Buffer.from(commonName, 'utf8')))));
  const now = new Date(Date.now() - 3600 * 1000); const end = new Date(now.getTime() + 3650 * 86400000);
  const serial = crypto.randomBytes(12); serial[0] &= 0x7f; if (serial[0] === 0) serial[0] = 1;
  const sans = [...new Set([commonName, ...altNames].filter(Boolean))].map((h) => {
    if (net.isIPv4(h)) return der(0x87, Buffer.from(h.split('.').map(Number)));
    if (net.isIPv6(h.replace(/^\[|\]$/g, ''))) return null;   // IPv6 literals: CN only
    return der(0x82, Buffer.from(h, 'ascii'));
  }).filter(Boolean);
  const exts = dSeq(
    dSeq(dOid('2.5.29.17'), der(0x04, dSeq(...sans))),                                              // subjectAltName
    dSeq(dOid('2.5.29.19'), der(0x01, Buffer.from([0xff])), der(0x04, dSeq())),                     // basicConstraints CA:false (critical)
    dSeq(dOid('2.5.29.15'), der(0x01, Buffer.from([0xff])), der(0x04, der(0x03, Buffer.from([0x07, 0x80])))), // keyUsage digitalSignature
    dSeq(dOid('2.5.29.37'), der(0x04, dSeq(dOid('1.3.6.1.5.5.7.3.1'))))                             // extKeyUsage serverAuth
  );
  const tbs = dSeq(der(0xa0, der(0x02, Buffer.from([2]))), der(0x02, serial), sigAlg, name, dSeq(dTime(now), dTime(end)), name, spki, der(0xa3, exts));
  const sig = crypto.sign('sha256', tbs, privateKey);
  const certDer = dSeq(tbs, sigAlg, der(0x03, Buffer.concat([Buffer.from([0]), sig])));
  return {
    certPem: '-----BEGIN CERTIFICATE-----\n' + certDer.toString('base64').match(/.{1,64}/g).join('\n') + '\n-----END CERTIFICATE-----\n',
    keyPem: privateKey.export({ type: 'pkcs8', format: 'pem' })
  };
}

/** Returns {cert,key}; creates / renews the pair when missing, malformed or within 14 days of expiry. */
function ensureCert(paths, commonName) {
  const cn = /^[a-z0-9.-]{1,253}$/i.test(commonName || '') ? commonName : 'localhost';
  try {
    const c = fs.readFileSync(paths.certPath, 'utf8'); const k = fs.readFileSync(paths.keyPath, 'utf8');
    if (c.includes('BEGIN CERTIFICATE') && k.includes('PRIVATE KEY')) {
      const exp = new Date(new crypto.X509Certificate(c).validTo).getTime();
      if (exp - Date.now() > 14 * 86400000) { try { fs.chmodSync(paths.keyPath, 0o600); } catch (_) { /* ignore */ } return { cert: c, key: k }; }
      Logger.warn('TLS certificate is about to expire: generating a new one (TLS share links will carry a new pin).');
    }
  } catch (_) { /* generate */ }
  try {
    ensureDir(paths.certDir);
    const { certPem, keyPem } = generateCert(cn, ['localhost']);
    writeFileAtomic(paths.keyPath, keyPem, 0o600); writeFileAtomic(paths.certPath, certPem, 0o600);
    certCache = null; Logger.ok('Generated self-signed ECDSA certificate (valid 10 years).');
    return { cert: certPem, key: keyPem };
  } catch (err) { Logger.error('Certificate generation failed: ' + err.message); return null; }
}
let certCache = null;
/** SHA-256 of the DER certificate (hex, lower) -> Xray `pcs`, Clash `fingerprint`, Hysteria2 `pinSHA256`. SHA-256 of the SPKI (base64) -> sing-box `certificate_public_key_sha256`. */
function certPins(certPath) {
  try {
    const st = fs.statSync(certPath); if (certCache && certCache.m === st.mtimeMs) return certCache.v;
    const x = new crypto.X509Certificate(fs.readFileSync(certPath));
    const v = { certHex: x.fingerprint256.replace(/:/g, '').toLowerCase(), spkiB64: crypto.createHash('sha256').update(x.publicKey.export({ type: 'spki', format: 'der' })).digest('base64') };
    certCache = { m: st.mtimeMs, v }; return v;
  } catch (_) { return { certHex: '', spkiB64: '' }; }
}

// ====================================================================
//  Self-healing child process wrapper
// ====================================================================
const PRIVATE_CIDRS = ['0.0.0.0/8', '10.0.0.0/8', '100.64.0.0/10', '127.0.0.0/8', '169.254.0.0/16', '172.16.0.0/12', '192.0.0.0/24', '192.168.0.0/16', '198.18.0.0/15', '224.0.0.0/4', '240.0.0.0/4', '::1/128', 'fc00::/7', 'fe80::/10', 'ff00::/8'];

/** Kill engines left behind by a previous (crashed) worker: they would hold memory and keep serving stale config. */
function reapStaleEngines(paths) {
  const reg = readJson(paths.pidFile, {});
  for (const [name, info] of Object.entries(reg || {})) {
    try {
      if (!info || !info.pid || info.pid === process.pid) continue;
      const cmd = readText(`/proc/${info.pid}/cmdline`); if (!cmd || !info.bin || !cmd.includes(info.bin)) continue;
      process.kill(info.pid, 'SIGKILL'); Logger.warn(`Stopped stale ${name} (pid ${info.pid}) from a previous run.`);
    } catch (_) { /* gone already */ }
  }
  try { fs.unlinkSync(paths.pidFile); } catch (_) { /* ignore */ }
}
const pidReg = { file: null, data: {} };
function registerPid(paths, name, pid, bin) { pidReg.file = paths.pidFile; pidReg.data[name] = { pid, bin }; writeFileAtomic(pidReg.file, JSON.stringify(pidReg.data), 0o600); }

class ManagedProcess {
  constructor({ name, bin, args, env, logFile, paths, quietLine, onStart }) {
    Object.assign(this, { name, bin, args, env: env || {}, paths, quietLine, onStart });
    this.child = null; this.stopping = false; this.restarting = false; this.crashes = []; this.restarts = 0; this.lastExit = null; this.startedAt = 0; this.backoff = 1000; this.timer = null;
    this.log = new RotatingLog(logFile);
    this.state = 'stopped';
  }
  pid() { const c = this.child; return c && c.exitCode === null && c.signalCode === null ? c.pid : 0; }   // signal-killed children have exitCode null but signalCode set
  running() { return this.pid() > 0; }
  start() {
    if (this.stopping || this.running()) return;
    try {
      const child = spawn(this.bin, this.args, { stdio: ['ignore', 'pipe', 'pipe'], env: { ...ENV, ...this.env }, detached: false });
      this.child = child; this.startedAt = Date.now(); this.state = 'running';
      registerPid(this.paths, this.name, child.pid, this.bin);
      Logger.info(`${this.name} started (pid ${child.pid})`);
      const onData = (buf) => {
        this.log.write(buf);
        for (const line of stripAnsi(buf.toString('utf8')).split('\n')) {
          if (!line.trim() || (this.quietLine && this.quietLine(line))) continue;
          if (/FATAL|ERROR|WARN|panic|\[(Warning|Error)\]|failed to/i.test(line)) logEvery(`${this.name}:${line.slice(0, 60)}`, 30000, () => console.log(`[${this.name}] ${line.trim().slice(0, 300)}`));
        }
      };
      child.stdout.on('data', onData); child.stderr.on('data', onData);
      child.stdout.on('error', () => {}); child.stderr.on('error', () => {});
      child.on('error', (e) => { Logger.error(`${this.name} process error: ${e.message}`); this.state = 'error'; this._schedule(); });
      child.on('exit', (code, sig) => this._onExit(child, code, sig));
      if (this.onStart) { try { this.onStart(child); } catch (_) { /* ignore */ } }
    } catch (err) { Logger.error(`${this.name} failed to spawn: ${err.message}`); this.state = 'error'; this._schedule(); }
  }
  _onExit(child, code, sig) {
    if (child !== this.child) return;
    const now = Date.now(); this.lastExit = { code, sig, at: now };
    if (this._expectExit) { this._expectExit(); this._expectExit = null; return; }
    if (this.stopping) { this.state = 'stopped'; return; }
    Logger.warn(`${this.name} exited (code ${code}, signal ${sig || '-'})`);
    this.crashes = this.crashes.filter((t) => now - t < 600000); this.crashes.push(now);
    if (now - this.startedAt > 60000) this.backoff = 1000;
    this._schedule();
  }
  _schedule() {
    if (this.stopping || this.timer) return;
    this.restarts++;
    const loop = this.crashes.length >= 8;                         // 8 crashes in 10 minutes: slow down, but NEVER give up
    const delay = loop ? 300000 : Math.min(60000, this.backoff) + Math.floor(Math.random() * 500);
    this.backoff = Math.min(60000, this.backoff * 2); this.state = loop ? 'crashloop' : 'restarting';
    Logger.warn(`Restarting ${this.name} in ${Math.round(delay / 1000)}s (restart #${this.restarts}${loop ? ', crash loop' : ''})`);
    this.timer = setTimeout(() => { this.timer = null; this.start(); }, delay); if (this.timer.unref) this.timer.unref();
  }
  /** graceful stop: SIGTERM, then SIGKILL after `ms` */
  _kill(ms = 6000) {
    return new Promise((resolve) => {
      const c = this.child; if (!c || c.exitCode !== null || c.signalCode !== null) return resolve();
      const t = setTimeout(() => { try { c.kill('SIGKILL'); } catch (_) { /* ignore */ } }, ms);
      this._expectExit = () => { clearTimeout(t); resolve(); };
      try { c.kill('SIGTERM'); } catch (_) { clearTimeout(t); this._expectExit = null; resolve(); }
    });
  }
  async restart(reason) {
    if (this.restarting) return; this.restarting = true;
    try { Logger.info(`Restarting ${this.name}${reason ? ' (' + reason + ')' : ''}`); if (this.timer) { clearTimeout(this.timer); this.timer = null; } await this._kill(); this.child = null; this.start(); } finally { this.restarting = false; }
  }
  async stop() { this.stopping = true; if (this.timer) { clearTimeout(this.timer); this.timer = null; } await this._kill(3000); this.log.flush(); this.state = 'stopped'; }
  status() { return { state: this.state, running: this.running(), pid: this.pid(), restarts: this.restarts, uptime: this.running() ? Math.round((Date.now() - this.startedAt) / 1000) : 0 }; }
}

// ====================================================================
//  sing-box
// ====================================================================
class SingBoxEngine {
  constructor(ctx) { this.ctx = ctx; this.cfg = ctx.cfg; this.paths = ctx.cfg.paths; this.proc = null; this.dropped = []; }

  build() {
    const { cfg, state, ports, urlPaths } = this.ctx; const en = cfg.enable; const P = this.paths;
    const inbounds = []; const meta = [];                       // meta[i] = port key (so a dropped inbound can hide its links)
    const add = (key, ib) => { inbounds.push(ib); meta.push(key); };
    const lo = (tag, key, extra) => add(key, { tag, listen: '127.0.0.1', listen_port: ports[key], ...extra });
    const ws = (p) => ({ type: 'ws', path: p, max_early_data: 2560, early_data_header_name: 'Sec-WebSocket-Protocol' });
    const hu = (p) => ({ type: 'httpupgrade', path: p });
    const U = state.uuid;
    const tlsFiles = { certificate_path: P.certPath, key_path: P.keyPath };

    if (ports.vlessWs) lo('vless-ws', 'vlessWs', { type: 'vless', users: [{ uuid: U }], transport: ws(urlPaths.vlessWs) });
    if (ports.vmessWs) lo('vmess-ws', 'vmessWs', { type: 'vmess', users: [{ uuid: U, alterId: 0 }], transport: ws(urlPaths.vmessWs) });
    if (ports.trojanWs) lo('trojan-ws', 'trojanWs', { type: 'trojan', users: [{ password: U }], transport: ws(urlPaths.trojanWs) });
    if (ports.vlessHu) lo('vless-hu', 'vlessHu', { type: 'vless', users: [{ uuid: U }], transport: hu(urlPaths.vlessHu) });
    if (ports.vmessHu) lo('vmess-hu', 'vmessHu', { type: 'vmess', users: [{ uuid: U, alterId: 0 }], transport: hu(urlPaths.vmessHu) });
    if (ports.trojanHu) lo('trojan-hu', 'trojanHu', { type: 'trojan', users: [{ password: U }], transport: hu(urlPaths.trojanHu) });
    if (ports.vlessGrpc) lo('vless-grpc', 'vlessGrpc', { type: 'vless', users: [{ uuid: U }], transport: { type: 'grpc', service_name: urlPaths.grpcService } });
    if (ports.trojanGrpc) lo('trojan-grpc', 'trojanGrpc', { type: 'trojan', users: [{ password: U }], transport: { type: 'grpc', service_name: urlPaths.trojanGrpcService } });
    if (ports.reality) {
      lo('vless-reality', 'reality', {
        type: 'vless', users: [{ uuid: U, flow: 'xtls-rprx-vision' }],
        tls: { enabled: true, server_name: cfg.reality.target, reality: { enabled: true, handshake: { server: (cfg.reality.dest.split(':')[0] || cfg.reality.target), server_port: (parseInt(cfg.reality.dest.split(':')[1], 10) || cfg.reality.targetPort) }, private_key: state.realityPrivateKey, short_id: [state.realityShortId] } }
      });
    }
    if (ports.anytls) lo('anytls', 'anytls', { type: 'anytls', users: [{ name: 'u', password: U }], tls: { enabled: true, server_name: cfg.anytls.sni, ...tlsFiles } });
    if (ports.shadowTls && ports.shadowTlsDetour) {
      lo('shadowtls', 'shadowTls', { type: 'shadowtls', version: 3, users: [{ name: 'u', password: state.shadowTlsPassword }], handshake: { server: cfg.shadowTls.sni, server_port: cfg.shadowTls.port }, strict_mode: true, detour: 'shadowtls-ss' });
      lo('shadowtls-ss', 'shadowTlsDetour', { type: 'shadowsocks', network: 'tcp', method: '2022-blake3-aes-256-gcm', password: state.shadowTlsSsKey });
    }
    if (ports.shadowsocks) lo('ss', 'shadowsocks', { type: 'shadowsocks', method: cfg.shadowsocks.method, password: state.shadowsocksPassword });
    if (ports.socks) lo('socks', 'socks', { type: 'socks', users: [{ username: cfg.socks.user, password: cfg.socks.pass }] });
    if (ports.httpProxy) lo('http', 'httpProxy', { type: 'http', users: [{ username: cfg.httpProxy.user, password: cfg.httpProxy.pass }] });

    if (en.hysteria2 && ports.hysteria2) {
      const h = cfg.hysteria2;
      add('hysteria2', {
        type: 'hysteria2', tag: 'hy2', listen: '::', listen_port: h.port,
        ...(h.upMbps ? { up_mbps: h.upMbps } : {}), ...(h.downMbps ? { down_mbps: h.downMbps } : {}),
        obfs: { type: h.obfs, password: state.hy2Obfs },
        users: [{ name: 'u', password: state.hy2Password }],
        tls: { enabled: true, server_name: h.sni, alpn: ['h3'], ...tlsFiles },
        ...(h.masquerade ? { masquerade: h.masquerade } : {})
      });
    }
    if (en.tuic && ports.tuic) add('tuic', { type: 'tuic', tag: 'tuic', listen: '::', listen_port: cfg.tuic.port, users: [{ name: 'u', uuid: U, password: state.hy2Password }], congestion_control: cfg.tuic.congestionController, tls: { enabled: true, server_name: cfg.tuic.sni, alpn: ['h3'], ...tlsFiles } });

    const rules = [];
    if (cfg.blockPrivateDestinations) rules.push({ action: 'resolve', strategy: 'prefer_ipv4' }, { ip_is_private: true, action: 'reject' });
    if (cfg.blockSmtp) rules.push({ port: [25], action: 'reject' });
    const out = {
      log: { level: 'warn', timestamp: true },
      inbounds,
      outbounds: [{ type: 'direct', tag: 'direct' }],
      route: { rules, final: 'direct' }
    };
    if (en.wireguard && ports.wireguard && state.wireguardPrivateKey && state.wireguardClientPublicKey) {
      out.endpoints = [{ type: 'wireguard', tag: 'wg-in', system: false, name: 'wg0', mtu: cfg.wireguard.mtu, address: [cfg.wireguard.serverIp], private_key: state.wireguardPrivateKey, listen_port: cfg.wireguard.port, peers: [{ public_key: state.wireguardClientPublicKey, allowed_ips: [cfg.wireguard.clientIp] }] }];
      meta.endpoint = 'wireguard';
    }
    return { config: out, meta };
  }

  check(obj) {
    const f = path.join(this.paths.dataDir, `.check-${process.pid}.json`);
    try {
      writeFileAtomic(f, JSON.stringify(obj), 0o600);
      const r = spawnSync(this.paths.singboxBin, ['check', '-c', f], { encoding: 'utf8', timeout: 20000 });
      return { ok: r.status === 0, err: stripAnsi((r.stderr || r.stdout || '').trim()) };
    } catch (e) { return { ok: false, err: e.message }; } finally { try { fs.unlinkSync(f); } catch (_) { /* ignore */ } }
  }

  /** Validate; if the engine rejects an inbound, drop only that inbound (and hide its links) instead of falling back to a minimal set. */
  validated() {
    const { config, meta } = this.build();
    let r = this.check(config); if (r.ok) return config;
    Logger.warn('sing-box rejected the configuration: ' + r.err.split('\n')[0].slice(0, 300));
    const dropKey = (i) => { const key = meta[i]; this.dropped.push({ tag: config.inbounds[i].tag, key, reason: r.err.split('\n')[0].slice(0, 160) }); config.inbounds.splice(i, 1); meta.splice(i, 1); delete this.ctx.ports[key]; if (key === 'shadowTls') delete this.ctx.ports.shadowTlsDetour; };
    for (let n = 0; n < 24 && !r.ok; n++) {
      const m = /inbounds\[(\d+)\]/.exec(r.err); const e = /endpoints\[(\d+)\]/.exec(r.err);
      if (e && config.endpoints) { this.dropped.push({ tag: 'wireguard', key: 'wireguard', reason: r.err.split('\n')[0].slice(0, 160) }); delete config.endpoints; delete this.ctx.ports.wireguard; }
      else if (m && Number(m[1]) < config.inbounds.length) dropKey(Number(m[1]));
      else {   // unknown error shape: probe inbounds one by one (last first)
        let fixed = false;
        for (let i = config.inbounds.length - 1; i >= 0 && !fixed; i--) { const trial = { ...config, inbounds: config.inbounds.filter((_, j) => j !== i) }; if (this.check(trial).ok) { dropKey(i); fixed = true; } }
        if (!fixed && config.endpoints) { const t2 = { ...config }; delete t2.endpoints; if (this.check(t2).ok) { delete config.endpoints; delete this.ctx.ports.wireguard; this.dropped.push({ tag: 'wireguard', key: 'wireguard', reason: 'rejected' }); fixed = true; } }
        if (!fixed) break;
      }
      r = this.check(config);
    }
    for (const d of this.dropped) Logger.warn(`sing-box: dropped "${d.tag}" (${d.reason}); its links are hidden.`);
    return r.ok ? config : null;
  }

  start(resources) {
    if (!fs.existsSync(this.paths.singboxBin)) { Logger.warn('sing-box missing: core engine skipped.'); return false; }
    const config = this.validated(); if (!config) { Logger.error('sing-box configuration is invalid even after removing optional inbounds.'); return false; }
    if (!config.inbounds.length && !config.endpoints) { Logger.warn('sing-box has no inbounds to run.'); return false; }
    writeFileAtomic(this.paths.singboxConfig, JSON.stringify(config, null, 2), 0o600);
    this.proc = new ManagedProcess({ name: 'sing-box', bin: this.paths.singboxBin, args: ['run', '-c', this.paths.singboxConfig], env: resources.goEnv(this.ctx.engineCount), logFile: this.paths.singboxLog, paths: this.paths });
    this.proc.start(); resources.children.set('sing-box', this.proc);
    return true;
  }
  stop() { return this.proc ? this.proc.stop() : Promise.resolve(); }
}

// ====================================================================
//  Xray-core (XHTTP, XHTTP+REALITY, Shadowsocks-WS)
// ====================================================================
class XrayEngine {
  constructor(ctx) { this.ctx = ctx; this.paths = ctx.cfg.paths; this.proc = null; }
  build() {
    const { cfg, state, ports, urlPaths } = this.ctx; const inbounds = [];
    if (ports.xhttp) inbounds.push({ tag: 'xhttp', listen: '127.0.0.1', port: ports.xhttp, protocol: 'vless', settings: { clients: [{ id: state.uuid, level: 0 }], decryption: 'none' }, streamSettings: { network: 'xhttp', security: 'none', xhttpSettings: { path: urlPaths.xhttp, mode: 'auto' } } });
    const encSettings = { clients: [{ id: state.uuid, level: 0 }], decryption: state.vlessEncDecryption };
    if (ports.xhttpEnc && state.vlessEncDecryption) inbounds.push({ tag: 'xhttp-enc', listen: '127.0.0.1', port: ports.xhttpEnc, protocol: 'vless', settings: encSettings, streamSettings: { network: 'xhttp', security: 'none', xhttpSettings: { path: urlPaths.xhttpEnc, mode: 'auto' } } });
    if (ports.wsEnc && state.vlessEncDecryption) inbounds.push({ tag: 'ws-enc', listen: '127.0.0.1', port: ports.wsEnc, protocol: 'vless', settings: encSettings, streamSettings: { network: 'ws', security: 'none', wsSettings: { path: urlPaths.wsEnc } } });
    if (ports.xhttpReality) {
      inbounds.push({
        tag: 'xhttp-reality', listen: '127.0.0.1', port: ports.xhttpReality, protocol: 'vless', settings: { clients: [{ id: state.uuid, level: 0 }], decryption: 'none' },
        streamSettings: { network: 'xhttp', security: 'reality', realitySettings: { show: false, target: cfg.xhttpReality.dest || `${cfg.xhttpReality.target}:${cfg.xhttpReality.targetPort}`, serverNames: [cfg.xhttpReality.target], privateKey: state.xrealPrivateKey, shortIds: [state.xrealShortId] }, xhttpSettings: { path: urlPaths.xhttp + 'r', mode: 'auto' } }
      });
    }
    if (ports.ssWs) inbounds.push({ tag: 'ss-ws', listen: '127.0.0.1', port: ports.ssWs, protocol: 'shadowsocks', settings: { method: cfg.shadowsocks.method, password: state.shadowsocksPassword, network: 'tcp' }, streamSettings: { network: 'ws', security: 'none', wsSettings: { path: urlPaths.ssWs } } });
    const rules = [];
    if (cfg.blockPrivateDestinations) rules.push({ type: 'field', ip: PRIVATE_CIDRS, outboundTag: 'block' });
    if (cfg.blockSmtp) rules.push({ type: 'field', port: '25', network: 'tcp', outboundTag: 'block' });
    return {
      log: { loglevel: 'warning' },
      policy: { levels: { 0: { handshake: 4, connIdle: 300, uplinkOnly: 2, downlinkOnly: 5, bufferSize: 128 } } },
      inbounds,
      outbounds: [{ protocol: 'freedom', tag: 'direct', ...(cfg.blockPrivateDestinations ? {} : { settings: { finalRules: [{ action: 'allow' }] } }), streamSettings: { sockopt: { domainStrategy: 'UseIPv4v6' } } }, { protocol: 'blackhole', tag: 'block' }],
      routing: { domainStrategy: 'IPOnDemand', rules }
    };
  }
  start(resources) {
    if (!fs.existsSync(this.paths.xrayBin)) return false;
    const cfgObj = this.build(); if (!cfgObj.inbounds.length) return false;
    writeFileAtomic(this.paths.xrayConfig, JSON.stringify(cfgObj, null, 2), 0o600);
    try {
      const t = spawnSync(this.paths.xrayBin, ['run', '-test', '-c', this.paths.xrayConfig], { encoding: 'utf8', timeout: 20000 });
      if (t.status !== 0) { Logger.error('Xray config test failed: ' + stripAnsi(t.stdout || t.stderr || '').trim().split('\n').slice(-3).join(' | ')); return false; }
    } catch (e) { Logger.warn('Xray config test could not run: ' + e.message); }
    this.proc = new ManagedProcess({ name: 'xray', bin: this.paths.xrayBin, args: ['run', '-c', this.paths.xrayConfig], env: resources.goEnv(this.ctx.engineCount), logFile: this.paths.xrayLog, paths: this.paths, quietLine: (l) => /deprecated|Please migrate/i.test(l) });
    this.proc.start(); resources.children.set('xray', this.proc); return true;
  }
  stop() { return this.proc ? this.proc.stop() : Promise.resolve(); }
}

// ====================================================================
//  Cloudflare tunnel (optional). Named tunnels now actually run (the old code never started them).
// ====================================================================
class ArgoTunnel {
  constructor(cfg, targetPort) { this.cfg = cfg; this.paths = cfg.paths; this.target = targetPort; this.proc = null; this.domain = ''; }
  async start(resources) {
    if (!this.cfg.enable.argo || !fs.existsSync(this.paths.cloudflaredBin)) return null;
    const named = this.cfg.argo.auth && this.cfg.argo.domain;
    const args = named ? ['tunnel', '--no-autoupdate', 'run'] : ['tunnel', '--no-autoupdate', '--metrics', '127.0.0.1:20241', '--url', `http://127.0.0.1:${this.target}`];
    this.proc = new ManagedProcess({ name: 'cloudflared', bin: this.paths.cloudflaredBin, args, env: named ? { TUNNEL_TOKEN: this.cfg.argo.auth } : {}, logFile: this.paths.cloudflaredLog, paths: this.paths });
    this.proc.start(); resources.children.set('cloudflared', this.proc);
    if (named) { this.domain = this.cfg.argo.domain; Logger.ok(`Cloudflare named tunnel started: ${this.domain}`); return this.domain; }
    const t0 = Date.now();
    while (Date.now() - t0 < 45000) {
      try { const r = await fetch('http://127.0.0.1:20241/quicktunnel', { signal: AbortSignal.timeout(1500) }); const j = await r.json(); if (j && j.hostname) { this.domain = String(j.hostname).toLowerCase(); break; } } catch (_) { /* not ready */ }
      const log = readText(this.paths.cloudflaredLog); const m = log && /https:\/\/([a-z0-9-]+\.trycloudflare\.com)/i.exec(log); if (m) { this.domain = m[1].toLowerCase(); break; }
      await sleep(2000);
    }
    this.domain ? Logger.ok(`Argo quick tunnel: ${this.domain}`) : Logger.warn('Argo tunnel hostname not found within 45s.');
    return this.domain || null;
  }
  stop() { return this.proc ? this.proc.stop() : Promise.resolve(); }
}

// ====================================================================
//  Share links / subscriptions
//  One generic builder emits URI + Clash Meta + sing-box outbound for the whole
//  VLESS/VMess/Trojan x (tcp|ws|httpupgrade|grpc|xhttp) x (none|tls|reality) family.
//  Every node name = <prefix> + <protocol label>; the prefix is edited live in the panel.
// ====================================================================
const enc = encodeURIComponent;
const FPS = ['chrome', 'firefox', 'safari', 'edge', 'ios', 'android', 'random', 'randomized', '360', 'qq'];

/** Minimal YAML emitter: strings are always double-quoted JSON strings (valid YAML), so no name/field can break the file. */
function toYaml(v, ind = 0) {
  const pad = ' '.repeat(ind);
  if (Array.isArray(v)) {
    if (v.every((x) => x === null || typeof x !== 'object')) return JSON.stringify(v);
    return v.map((x) => `${pad}- ${toYaml(x, ind + 2).replace(/^\s+/, '')}`).join('\n');
  }
  if (v && typeof v === 'object') {
    return Object.entries(v).filter(([, x]) => x !== undefined && x !== null).map(([k, x]) => {
      const key = /^[A-Za-z0-9_-]+$/.test(k) ? k : JSON.stringify(k);
      if (x && typeof x === 'object' && !(Array.isArray(x) && x.every((y) => y === null || typeof y !== 'object'))) return `${pad}${key}:\n${toYaml(x, ind + 2)}`;
      return `${pad}${key}: ${toYaml(x, ind + 2)}`;
    }).join('\n');
  }
  return typeof v === 'string' ? JSON.stringify(v) : String(v);
}

class LinkGenerator {
  /** @param ctx {cfg, state, ports, urlPaths, legacy, prefix, argoDomain} */
  constructor(ctx, host) {
    const { cfg, state, ports, urlPaths } = ctx;
    Object.assign(this, { cfg, state, ports, urlPaths, argoDomain: ctx.argoDomain || '' });
    this.prefix = ctx.prefix === undefined ? '' : ctx.prefix;
    this.host = cfg.forceHost || host || cfg.domain || '127.0.0.1';
    this.port = envInt(E('LINK_PORT'), 0) || (cfg.edge ? 443 : cfg.publicPort);
    this.edgeTls = envBool(E('LINK_TLS'), cfg.edge && this.port === 443);       // TLS is terminated in front of us (real certificate)
    this.pins = !this.edgeTls ? certPins(cfg.paths.certPath) : { certHex: '', spkiB64: '' };
    this.allowInsecure = envBool(E('LINK_ALLOW_INSECURE'), false);              // legacy clients that ignore pins; off by default
    this.ech = envBool(E('LINK_ECH'), false);                                   // Encrypted Client Hello for CDN-fronted (edge) TLS nodes; only helps where the CDN supports ECH
    this.fragment = envBool(E('LINK_FRAGMENT'), false);                         // sing-box TLS ClientHello fragmentation (helps on Iranian mobile ISPs)
    let fp = (E('LINK_FP') || 'chrome').toLowerCase(); if (['none', 'off', 'false'].includes(fp)) fp = ''; else if (!FPS.includes(fp)) fp = 'chrome';
    const alpnRaw = E('LINK_ALPN'); const alpn = alpnRaw === undefined ? ['http/1.1'] : /^(none|off|false)$/i.test(alpnRaw) ? [] : alpnRaw.split(',').map((x) => x.trim()).filter(Boolean);
    const baseSni = (cfg.forceHost && cfg.domain) ? cfg.domain : this.host;
    const sni = normalizeHost(E('LINK_SNI')) || (isIpLiteral(baseSni) ? (cfg.domain || 'www.bing.com') : baseSni);
    this.tlsOpt = { fp, alpn, sni, wsHost: normalizeHost(E('LINK_HOST')) || sni };
    this.plainHost = normalizeHost(E('LINK_HOST')) || this.host;
    this.plainOk = this.edgeTls || cfg.allowPlaintext;                          // may we hand out unencrypted-transport links?
  }
  name(t) { return this.prefix + t; }
  /** selector-group label: the prefix without trailing separators ("MyVPN | " -> "MyVPN") */
  groupName() { return this.prefix.replace(/[\s|:·•\/\\\-–—_>»]+$/u, '').trim() || 'Proxy'; }

  // ---------- generic VLESS / VMess / Trojan node ----------
  /** s: {proto, transport, security, label, path, service, mode, sni, hostHdr, alpn, flow, reality:{pbk,sid}, server, port, compat, note} */
  xnode(s) {
    if (s.transport === 'xhttp' && s.extra === undefined) s.extra = this.xhttpExtra(s.mode || 'auto');
    const name = this.name(s.label); const o = this.tlsOpt; const U = this.state.uuid;
    const server = s.server || this.host; const port = s.port || this.port;
    const tlsOn = s.security === 'tls'; const real = s.security === 'reality';
    const sni = s.sni || o.sni; const alpn = s.alpn || o.alpn; const hostHdr = s.hostHdr || (tlsOn ? o.wsHost : this.plainHost);
    const pinned = tlsOn && !this.edgeTls && !s.server && this.pins.certHex;     // our own self-signed certificate
    const cred = U;
    let uri = null;
    // ---- URI ----
    if (s.proto === 'vmess') {
      if (s.transport === 'ws' || s.transport === 'httpupgrade' || s.transport === 'tcp') {
        const v = { v: '2', ps: name, add: server, port: String(port), id: U, aid: '0', scy: 'auto', net: s.transport, type: 'none', host: s.transport === 'tcp' ? '' : hostHdr, path: s.path || '', tls: tlsOn ? 'tls' : '' };
        if (tlsOn) { v.sni = sni; if (alpn.length) v.alpn = alpn.join(','); if (o.fp) v.fp = o.fp; if (pinned) v.pcs = this.pins.certHex; if (pinned && this.allowInsecure) v.allowInsecure = true; }
        uri = 'vmess://' + Buffer.from(JSON.stringify(v)).toString('base64');
      }
    } else {
      const q = [];
      if (s.proto === 'vless') q.push('encryption=' + (s.encryption || 'none'));
      q.push('security=' + (real ? 'reality' : tlsOn ? 'tls' : 'none'));
      if (tlsOn || real) { q.push('sni=' + enc(sni)); if (o.fp) q.push('fp=' + enc(real ? (o.fp || 'chrome') : o.fp)); }
      if (tlsOn && alpn.length) q.push('alpn=' + enc(alpn.join(',')));
      if (tlsOn && pinned) { q.push('pcs=' + this.pins.certHex); if (this.allowInsecure) q.push('allowInsecure=1'); }
      if (real) { q.push('pbk=' + enc(s.reality.pbk), 'sid=' + s.reality.sid); if (!o.fp) q.push('fp=chrome'); }
      q.push('type=' + (s.transport === 'grpc' ? 'grpc' : s.transport));
      if (s.flow) q.push('flow=' + s.flow);
      if (['ws', 'httpupgrade', 'xhttp'].includes(s.transport)) q.push('host=' + enc(hostHdr), 'path=' + enc(s.path));
      if (s.transport === 'xhttp') q.push('mode=' + (s.mode || 'auto'));
      if (s.transport === 'xhttp' && s.extra) q.push('extra=' + enc(JSON.stringify(s.extra)));
      if (s.transport === 'grpc') q.push('serviceName=' + enc(s.service), 'mode=gun');
      uri = `${s.proto}://${s.proto === 'trojan' ? enc(cred) : cred}@${server}:${port}?${q.join('&')}#${enc(name)}`;
    }
    // ---- Clash Meta ----
    let clash = null;
    if (s.transport !== 'xhttp' && !s.encryption && !(s.proto === 'trojan' && !tlsOn && !real)) {
      clash = { name, type: s.proto, server, port };
      if (s.proto === 'trojan') clash.password = cred; else clash.uuid = U;
      if (s.proto === 'vmess') { clash.alterId = 0; clash.cipher = 'auto'; }
      if (s.flow) clash.flow = s.flow;
      if (s.transport === 'ws' || s.transport === 'httpupgrade') { clash.network = 'ws'; clash['ws-opts'] = { path: s.path, headers: { Host: hostHdr }, ...(s.transport === 'httpupgrade' ? { 'v2ray-http-upgrade': true } : {}) }; }
      if (s.transport === 'grpc') { clash.network = 'grpc'; clash['grpc-opts'] = { 'grpc-service-name': s.service }; }
      if (tlsOn || real) {
        clash.tls = true; clash[s.proto === 'trojan' ? 'sni' : 'servername'] = sni;
        if (o.fp) clash['client-fingerprint'] = o.fp === 'randomized' ? 'random' : o.fp; else if (real) clash['client-fingerprint'] = 'chrome';
        if (alpn.length && tlsOn) clash.alpn = alpn;
        if (this.ech && this.edgeTls && tlsOn) clash['ech-opts'] = { enable: true };
        clash['skip-cert-verify'] = false;
        if (pinned) clash.fingerprint = this.pins.certHex;
        if (real) clash['reality-opts'] = { 'public-key': s.reality.pbk, 'short-id': s.reality.sid };
      } else if (s.proto !== 'trojan') clash.tls = false;
      clash.udp = true;
    }
    // ---- sing-box outbound ----
    let sb = null;
    if (s.transport !== 'xhttp' && !s.encryption) {     // official sing-box has no VLESS Encryption: those nodes are link-only
      sb = { type: s.proto, tag: name, server, server_port: port };
      if (s.proto === 'trojan') sb.password = cred; else sb.uuid = U;
      if (s.proto === 'vmess') { sb.security = 'auto'; sb.alter_id = 0; }
      if (s.flow) sb.flow = s.flow;
      if (tlsOn || real) {
        sb.tls = { enabled: true, server_name: sni };
        if (alpn.length && tlsOn) sb.tls.alpn = alpn;
        if (o.fp) sb.tls.utls = { enabled: true, fingerprint: o.fp }; else if (real) sb.tls.utls = { enabled: true, fingerprint: 'chrome' };
        if (pinned) sb.tls.certificate_public_key_sha256 = [this.pins.spkiB64];
        if (real) sb.tls.reality = { enabled: true, public_key: s.reality.pbk, short_id: s.reality.sid };
        if (this.fragment && tlsOn) sb.tls.fragment = true;
        if (this.ech && this.edgeTls && tlsOn) sb.tls.ech = { enabled: true };
      }
      if (s.transport === 'ws') sb.transport = { type: 'ws', path: s.path, headers: { Host: hostHdr } };
      else if (s.transport === 'httpupgrade') sb.transport = { type: 'httpupgrade', path: s.path, host: hostHdr };
      else if (s.transport === 'grpc') sb.transport = { type: 'grpc', service_name: s.service };
    }
    return { name, type: s.label, label: s.desc || s.label, compat: s.compat !== false && !!uri, uri, clash, sb: sb ? [sb] : null, note: s.note || null, secure: !!(tlsOn || real || s.encryption || s.proto === 'vmess'), spec: s, tcpTls: !!(sb && sb.tls && sb.tls.enabled) };
  }

  has(k) { return !!this.ports[k]; }

  /**
   * XHTTP client tuning that travels inside the share link (`extra=`). Since Xray 25.10.15 the client default is a single
   * connection per session, which makes DPI-visible connection bursts; this restores a bounded pool that is rotated on a timer,
   * which is what the Iranian/Russian communities report as the stable setting. Override with XHTTP_EXTRA='{...json...}'.
   */
  xhttpExtra(mode) {
    if (!this.cfg.anti.xmux) return undefined;
    const custom = E('XHTTP_EXTRA');
    if (custom) { try { const j = JSON.parse(custom); if (j && typeof j === 'object') return j; } catch (_) { /* fall back to the default */ } }
    const x = { xmux: { maxConcurrency: '16-32', maxConnections: 0, cMaxReuseTimes: 0, hMaxRequestTimes: '600-900', hMaxReusableSecs: '1800-3000', hKeepAlivePeriod: 0 } };
    return x;
  }

  nodes(opts = {}) {
    const { cfg, urlPaths: P, state } = this; const en = cfg.enable; const out = [];
    const real = (k) => ({ pbk: k === 'x' ? state.xrealPublicKey : state.realityPublicKey, sid: k === 'x' ? state.xrealShortId : state.realityShortId });
    const trio = [['vless', 'VLESS', 'vlessWs', 'ws', P.vlessWs, 'WS'], ['vmess', 'VMess', 'vmessWs', 'ws', P.vmessWs, 'WS'], ['trojan', 'Trojan', 'trojanWs', 'ws', P.trojanWs, 'WS'],
      ['vless', 'VLESS', 'vlessHu', 'httpupgrade', P.vlessHu, 'HTTPUpgrade'], ['vmess', 'VMess', 'vmessHu', 'httpupgrade', P.vmessHu, 'HTTPUpgrade'], ['trojan', 'Trojan', 'trojanHu', 'httpupgrade', P.trojanHu, 'HTTPUpgrade']];

    // --- TLS-camouflaged first (best against DPI) ---
    if (this.has('reality')) out.push(this.xnode({ proto: 'vless', transport: 'tcp', security: 'reality', flow: 'xtls-rprx-vision', label: 'Reality', desc: 'VLESS · REALITY · Vision', sni: cfg.reality.target, reality: real('s') }));
    if (this.has('xhttpReality')) {
      // One server inbound, three client behaviours: if DPI starts cutting one traffic shape, switch to another (the auto group does it for you).
      const xr = { proto: 'vless', transport: 'xhttp', security: 'reality', sni: cfg.xhttpReality.target, path: P.xhttp + 'r', reality: real('x'), note: 'Xray-core clients: v2rayN, v2rayNG, Hiddify (Xray core), Streisand' };
      out.push(this.xnode({ ...xr, label: 'XHTTP-Reality', desc: 'VLESS · XHTTP · REALITY', mode: 'auto' }));
      out.push(this.xnode({ ...xr, label: 'XHTTP-Reality-PacketUp', desc: 'VLESS · XHTTP · REALITY · packet-up (many small requests, looks like web browsing)', mode: 'packet-up' }));
      out.push(this.xnode({ ...xr, label: 'XHTTP-Reality-StreamUp', desc: 'VLESS · XHTTP · REALITY · stream-up', mode: 'stream-up' }));
    }

    // --- WebSocket / HTTPUpgrade family: TLS variants (gate's own TLS, or the platform edge's) ---
    for (const [proto, PL, key, tr, path, TL] of trio) {
      if (!this.has(key)) continue;
      out.push(this.xnode({ proto, transport: tr, security: 'tls', label: `${PL}-${TL}-TLS`, path, desc: `${PL} · ${TL} · TLS` }));
    }
    // --- plain-transport variants: only with an opt-in (VMess has its own encryption, so it is always allowed) ---
    if (!this.edgeTls) {
      for (const [proto, PL, key, tr, path, TL] of trio) {
        if (!this.has(key) || (!this.plainOk && proto !== 'vmess')) continue;
        out.push(this.xnode({ proto, transport: tr, security: 'none', label: `${PL}-${TL}`, path, desc: `${PL} · ${TL} · no TLS` }));
      }
    }
    // --- gRPC ---
    if (!this.edgeTls) {
      if (this.has('vlessGrpc')) out.push(this.xnode({ proto: 'vless', transport: 'grpc', security: 'tls', label: 'VLESS-gRPC-TLS', service: P.grpcService, alpn: ['h2'], desc: 'VLESS · gRPC · TLS' }));
      if (this.has('trojanGrpc')) out.push(this.xnode({ proto: 'trojan', transport: 'grpc', security: 'tls', label: 'Trojan-gRPC-TLS', service: P.trojanGrpcService, alpn: ['h2'], desc: 'Trojan · gRPC · TLS' }));
      if (this.has('vlessGrpc') && this.plainOk) out.push(this.xnode({ proto: 'vless', transport: 'grpc', security: 'none', label: 'VLESS-gRPC', service: P.grpcService, desc: 'VLESS · gRPC · no TLS' }));
    }
    // --- XHTTP behind a TLS edge / plain ---
    if (this.has('xhttp')) {
      if (this.edgeTls) out.push(this.xnode({ proto: 'vless', transport: 'xhttp', security: 'tls', label: 'VLESS-XHTTP-TLS', path: P.xhttp, mode: E('XHTTP_MODE') || 'packet-up', alpn: (E('XHTTP_ALPN') || 'h2').split(',').map((x) => x.trim()).filter(Boolean), desc: 'VLESS · XHTTP · TLS', note: 'Xray-core clients only' }));
      else if (this.plainOk) out.push(this.xnode({ proto: 'vless', transport: 'xhttp', security: 'none', label: 'VLESS-XHTTP', path: P.xhttp, mode: 'packet-up', desc: 'VLESS · XHTTP · no TLS', note: 'Xray-core clients only' }));
    }
    // --- VLESS Encryption (Xray, ML-KEM-768 + X25519 key exchange): encrypted end to end, so it is safe on plain HTTP and through any CDN ---
    const VE = state.vlessEncEncryption; const veNote = 'Xray-core clients (v2rayN, v2rayNG, Hiddify, Streisand). End-to-end post-quantum encryption: the CDN or edge cannot read the content.';
    if (VE && this.has('xhttpEnc')) {
      out.push(this.xnode({ proto: 'vless', transport: 'xhttp', security: 'tls', label: 'VLESS-XHTTP-Enc-TLS', path: P.xhttpEnc, mode: E('XHTTP_MODE') || (this.edgeTls ? 'packet-up' : 'auto'), alpn: (E('XHTTP_ALPN') || 'h2').split(',').map((x) => x.trim()).filter(Boolean), encryption: VE, desc: 'VLESS · XHTTP · Encryption · TLS', note: veNote }));
      if (!this.edgeTls) out.push(this.xnode({ proto: 'vless', transport: 'xhttp', security: 'none', label: 'VLESS-XHTTP-Enc', path: P.xhttpEnc, mode: 'packet-up', encryption: VE, desc: 'VLESS · XHTTP · Encryption · no TLS', note: veNote }));
    }
    if (VE && this.has('wsEnc')) {
      out.push(this.xnode({ proto: 'vless', transport: 'ws', security: 'tls', label: 'VLESS-WS-Enc-TLS', path: P.wsEnc, encryption: VE, desc: 'VLESS · WS · Encryption · TLS', note: veNote }));
      if (!this.edgeTls) out.push(this.xnode({ proto: 'vless', transport: 'ws', security: 'none', label: 'VLESS-WS-Enc', path: P.wsEnc, encryption: VE, desc: 'VLESS · WS · Encryption · no TLS', note: veNote }));
    }
    // --- Shadowsocks over WebSocket (plain WS, so only off-edge; it encrypts by itself) ---
    if (this.has('ssWs') && !this.edgeTls) out.push(this.ssNode({ ws: true }));

    // --- UDP / QUIC family ---
    if (this.has('hysteria2')) out.push(this.hy2Node());
    if (this.has('tuic')) out.push(this.tuicNode());
    if (this.has('anytls')) out.push(this.anytlsNode());
    if (this.has('shadowTls') && this.has('shadowTlsDetour')) out.push(this.shadowTlsNode());
    if (this.has('shadowsocks')) out.push(this.ssNode({ ws: false }));
    if (this.has('wireguard')) { const w = this.wgNode(); if (w) out.push(w); }
    if (en.argo && this.argoDomain) out.push(this.argoNode());

    // --- Cloudflare "clean IP" variants: same CDN node, dialled at an address your ISP has not blocked (SNI/Host stay on your domain) ---
    if (this.edgeTls && cfg.anti.cdnAddresses.length) {
      const base = out.filter((n) => n.spec && n.spec.security === 'tls' && !n.spec.server && ['xhttp', 'ws'].includes(n.spec.transport) && /^(VLESS-XHTTP-Enc-TLS|VLESS-XHTTP-TLS|VLESS-WS-Enc-TLS|VLESS-WS-TLS)$/.test(n.type));
      for (const addr of cfg.anti.cdnAddresses) for (const n of base) out.push(this.xnode({ ...n.spec, server: addr, label: `${n.spec.label} @${addr}`, sni: this.tlsOpt.sni, hostHdr: this.tlsOpt.wsHost }));
    }
    const allowLocal = opts.allowLocalHostLinks !== undefined ? opts.allowLocalHostLinks : cfg.allowLocalHostLinks;
    return (allowLocal || !isLocalHost(this.host)) ? out : [];
  }

  ssNode({ ws }) {
    const { cfg, state } = this; const method = cfg.shadowsocks.method; const pass = state.shadowsocksPassword; const name = this.name(ws ? 'Shadowsocks-WS' : 'Shadowsocks');
    const userinfo = /^2022-/i.test(method) ? enc(method) + ':' + enc(pass) : Buffer.from(`${method}:${pass}`).toString('base64url');
    if (!ws) {
      return { name, type: 'Shadowsocks', label: 'Shadowsocks', compat: true, secure: true, uri: `ss://${userinfo}@${this.host}:${this.port}#${enc(name)}`, clash: { name, type: 'ss', server: this.host, port: this.port, cipher: method, password: pass, udp: true }, sb: [{ type: 'shadowsocks', tag: name, server: this.host, server_port: this.port, method, password: pass }], note: 'Plain Shadowsocks is easy to detect and is blocked in China/Iran; prefer REALITY.' };
    }
    const hostHdr = this.plainHost; const opts = `mode=websocket;host=${hostHdr};path=${this.urlPaths.ssWs};mux=0`;
    return { name, type: 'Shadowsocks-WS', label: 'Shadowsocks · WebSocket', compat: true, secure: true, uri: `ss://${userinfo}@${this.host}:${this.port}/?plugin=${enc('v2ray-plugin;' + opts)}#${enc(name)}`,
      clash: { name, type: 'ss', server: this.host, port: this.port, cipher: method, password: pass, plugin: 'v2ray-plugin', 'plugin-opts': { mode: 'websocket', host: hostHdr, path: this.urlPaths.ssWs, tls: false, mux: false } },
      sb: [{ type: 'shadowsocks', tag: name, server: this.host, server_port: this.port, method, password: pass, plugin: 'v2ray-plugin', plugin_opts: opts }], note: 'Shadowsocks + v2ray-plugin (websocket)' };
  }
  hy2Node() {
    const { cfg, state } = this; const h = cfg.hysteria2; const gecko = h.obfs === 'gecko'; const name = this.name('Hysteria2'); const sni = h.sni; const pin = this.pins.certHex;
    const pinColon = pin.toUpperCase().match(/.{2}/g) ? pin.toUpperCase().match(/.{2}/g).join(':') : '';
    const tls = { enabled: true, server_name: sni, alpn: ['h3'], ...(this.pins.spkiB64 ? { certificate_public_key_sha256: [this.pins.spkiB64] } : {}) };
    const rates = (h.clientUp && h.clientDown) ? { up_mbps: h.clientUp, down_mbps: h.clientDown } : {};      // switches the client from BBR to Brutal: right for throttled uplinks, but only with TRUE line speeds
    return { name, type: 'Hysteria2', label: `Hysteria2 · ${gecko ? 'Gecko' : 'Salamander'} (UDP)`, compat: !gecko, secure: true, note: `UDP port ${h.port} must be open.` + (gecko ? ' Gecko obfuscation needs sing-box 1.14+ clients (sing-box, Hiddify): use the sing-box subscription.' : ' Port-hopping needs a firewall redirect on the server.'),
      uri: gecko ? null : `hysteria2://${enc(state.hy2Password)}@${this.host}:${h.port}?obfs=salamander&obfs-password=${enc(state.hy2Obfs)}&sni=${enc(sni)}&insecure=1${pinColon ? '&pinSHA256=' + enc(pinColon) : ''}#${enc(name)}`,
      clash: gecko ? null : { name, type: 'hysteria2', server: this.host, port: h.port, password: state.hy2Password, obfs: 'salamander', 'obfs-password': state.hy2Obfs, sni, 'skip-cert-verify': false, fingerprint: pin || undefined, alpn: ['h3'], ...(rates.up_mbps ? { up: `${rates.up_mbps} Mbps`, down: `${rates.down_mbps} Mbps` } : {}) },
      sb: [{ type: 'hysteria2', tag: name, server: this.host, server_port: h.port, password: state.hy2Password, ...rates, obfs: { type: h.obfs, password: state.hy2Obfs }, tls }] };
  }
  tuicNode() {
    const { cfg, state } = this; const t = cfg.tuic; const name = this.name('TUIC'); const pin = this.pins.certHex;
    return { name, type: 'TUIC', label: 'TUIC v5 (UDP)', compat: false, secure: true, note: `UDP port ${t.port} must be open.`,
      uri: `tuic://${state.uuid}:${enc(state.hy2Password)}@${this.host}:${t.port}?congestion_control=${t.congestionController}&alpn=h3&sni=${enc(t.sni)}&allow_insecure=1&insecure=1${pin ? '&pcs=' + pin : ''}#${enc(name)}`,
      clash: { name, type: 'tuic', server: this.host, port: t.port, uuid: state.uuid, password: state.hy2Password, alpn: ['h3'], sni: t.sni, 'skip-cert-verify': false, fingerprint: pin || undefined, 'congestion-controller': t.congestionController, udp: true },
      sb: [{ type: 'tuic', tag: name, server: this.host, server_port: t.port, uuid: state.uuid, password: state.hy2Password, congestion_control: t.congestionController, tls: { enabled: true, server_name: t.sni, alpn: ['h3'], ...(this.pins.spkiB64 ? { certificate_public_key_sha256: [this.pins.spkiB64] } : {}) } }] };
  }
  anytlsNode() {
    const { cfg, state } = this; const name = this.name('AnyTLS'); const sni = cfg.anytls.sni; const o = this.tlsOpt;
    const tls = { enabled: true, server_name: sni, ...(o.fp ? { utls: { enabled: true, fingerprint: o.fp } } : {}), ...(this.pins.spkiB64 ? { certificate_public_key_sha256: [this.pins.spkiB64] } : {}) };
    return { name, type: 'AnyTLS', label: 'AnyTLS', compat: false, secure: true, tcpTls: true, uri: null, note: 'No standard share link: use the sing-box or Clash subscription (Hiddify, NekoBox, sing-box, mihomo).',
      clash: { name, type: 'anytls', server: this.host, port: this.port, password: state.uuid, sni, 'client-fingerprint': o.fp || 'chrome', 'skip-cert-verify': false, fingerprint: this.pins.certHex || undefined, udp: true, 'idle-session-check-interval': 30, 'idle-session-timeout': 30, 'min-idle-session': 0 },
      sb: [{ type: 'anytls', tag: name, server: this.host, server_port: this.port, password: state.uuid, tls }] };
  }
  shadowTlsNode() {
    const { cfg, state } = this; const name = this.name('ShadowTLS'); const sni = cfg.shadowTls.sni; const o = this.tlsOpt;
    return { name, type: 'ShadowTLS', label: 'ShadowTLS v3 · Shadowsocks-2022', compat: false, secure: true, uri: null, note: 'Use Hiddify, sing-box, NekoBox or mihomo.',
      clash: { name, type: 'ss', server: this.host, port: this.port, cipher: '2022-blake3-aes-256-gcm', password: state.shadowTlsSsKey, udp: true, plugin: 'shadow-tls', 'plugin-opts': { host: sni, password: state.shadowTlsPassword, version: 3 } },
      sb: [{ type: 'shadowsocks', tag: name, method: '2022-blake3-aes-256-gcm', password: state.shadowTlsSsKey, detour: name + ' (shadowtls)' }, { type: 'shadowtls', tag: name + ' (shadowtls)', server: this.host, server_port: this.port, version: 3, password: state.shadowTlsPassword, tls: { enabled: true, server_name: sni, ...(o.fp ? { utls: { enabled: true, fingerprint: o.fp } } : {}) } }] };
  }
  wgNode() {
    const { cfg, state } = this; if (!state.wireguardClientPrivateKey || !state.wireguardPublicKey) return null;
    const w = cfg.wireguard; const name = this.name('WireGuard'); const ifaceAddr = w.clientIp.endsWith('/32') ? w.clientIp.replace('/32', '/24') : w.clientIp;
    const wgConf = ['[Interface]', `PrivateKey = ${state.wireguardClientPrivateKey}`, `Address = ${ifaceAddr}`, 'DNS = 1.1.1.1, 9.9.9.9', `MTU = ${w.mtu}`, '', '[Peer]', `PublicKey = ${state.wireguardPublicKey}`, `Endpoint = ${this.host}:${w.port}`, 'AllowedIPs = 0.0.0.0/0, ::/0', 'PersistentKeepalive = 25', ''].join('\n');
    return { name, type: 'WireGuard', label: 'WireGuard (UDP)', compat: false, secure: true, uri: null, wgConf, note: 'UDP port ' + w.port + ' must be open. Often blocked in China/Iran.',
      clash: { name, type: 'wireguard', server: this.host, port: w.port, ip: w.clientIp.replace(/\/.*$/, ''), 'public-key': state.wireguardPublicKey, 'private-key': state.wireguardClientPrivateKey, udp: true, mtu: w.mtu, 'remote-dns-resolve': true, dns: ['1.1.1.1', '9.9.9.9'] },
      sb: null, sbEndpoint: { type: 'wireguard', tag: name, address: [w.clientIp], private_key: state.wireguardClientPrivateKey, mtu: w.mtu, peers: [{ address: this.host, port: w.port, public_key: state.wireguardPublicKey, allowed_ips: ['0.0.0.0/0', '::/0'], persistent_keepalive_interval: 25 }] } };
  }
  argoNode() {
    const d = this.argoDomain; const n = this.xnode({ proto: 'vless', transport: 'ws', security: 'tls', label: 'VLESS-Argo', path: this.urlPaths.vlessWs, server: d, port: 443, sni: d, hostHdr: d, desc: 'VLESS · WS · Cloudflare tunnel' }); return n;
  }

  // ---------- outputs ----------
  static usable(list, mode) { return list.filter((n) => (mode === 'v2ray' ? n.compat && n.uri : true)); }
  /** Strongest-camouflage-first order used by the auto-selection groups. */
  static get PRIORITY() { return ['Reality', 'XHTTP-Reality', 'XHTTP-Reality-PacketUp', 'XHTTP-Reality-StreamUp', 'AnyTLS', 'ShadowTLS', 'VLESS-XHTTP-Enc-TLS', 'VLESS-XHTTP-TLS', 'Hysteria2', 'VLESS-WS-Enc-TLS', 'VLESS-WS-TLS', 'VLESS-gRPC-TLS', 'Trojan-WS-TLS', 'VMess-WS-TLS', 'TUIC']; }
  /** A short list for automatic testing: probing every node every few minutes is itself a traffic pattern, so only the useful ones are tested. */
  curated(list, max = 10) {
    const rank = (n) => { const i = LinkGenerator.PRIORITY.findIndex((p) => n.type === p || n.type.startsWith(p + ' @')); return i < 0 ? 99 : i; };
    return list.filter((n) => n.secure && rank(n) < 99).sort((a, b) => rank(a) - rank(b)).slice(0, max);
  }
  autoSeconds() { const m = /^(\d+)(s|m|h)$/.exec(this.cfg.anti.autoInterval); return m ? Number(m[1]) * { s: 1, m: 60, h: 3600 }[m[2]] : 180; }

  clashYaml(list) {
    const px = list.filter((n) => n.clash).map((n) => n.clash); const names = px.map((p) => p.name); const grp = this.groupName();
    const auto = this.curated(list.filter((n) => n.clash), 10).map((n) => n.name);
    const doc = {
      'mixed-port': 7890, 'allow-lan': false, mode: 'rule', 'log-level': 'warning', ipv6: false,
      proxies: px,
      'proxy-groups': [{ name: grp, type: 'select', proxies: ['Auto', ...names] }, { name: 'Auto', type: 'url-test', url: 'http://cp.cloudflare.com/generate_204', interval: this.autoSeconds(), tolerance: 150, lazy: true, proxies: auto.length ? auto : names }],
      rules: [
        'IP-CIDR,127.0.0.0/8,DIRECT,no-resolve', 'IP-CIDR,10.0.0.0/8,DIRECT,no-resolve', 'IP-CIDR,172.16.0.0/12,DIRECT,no-resolve', 'IP-CIDR,192.168.0.0/16,DIRECT,no-resolve', 'IP-CIDR,169.254.0.0/16,DIRECT,no-resolve',
        'AND,((NETWORK,UDP),(DST-PORT,443)),REJECT',          // QUIC over a proxy is slow and delays pages/Meet; refusing it makes browsers fall back to TCP immediately
        `MATCH,${grp.replace(/,/g, ' ')}`]
    };
    return `# ${this.cfg.brand} — Clash Meta (mihomo) subscription\n` + toYaml(doc) + '\n';
  }
  singboxJson(list) {
    const obs = []; const tags = []; const endpoints = [];
    for (const n of list) { if (n.sbEndpoint) { endpoints.push(n.sbEndpoint); tags.push(n.name); } if (!n.sb) continue; obs.push(...n.sb); tags.push(n.name); }
    // ClientHello fragment variants of the best single-outbound TLS nodes. Which mode survives depends on the ISP and changes over time,
    // so every variant is offered and the Auto group keeps whichever one currently works (the plain node wins whenever it works: lowest latency).
    const variants = [];
    if (this.cfg.anti.fragmentProfiles) {
      const modes = [['frag', { fragment: true }], ['rec', { record_fragment: true }], ['frag+rec', { fragment: true, record_fragment: true }]];
      for (const n of this.curated(list.filter((x) => x.tcpTls && x.sb && x.sb.length === 1), 3)) {
        for (const [suffix, flags] of modes) { const o = JSON.parse(JSON.stringify(n.sb[0])); o.tag = `${n.name} [${suffix}]`; Object.assign(o.tls, flags); variants.push(o); }
      }
    }
    const auto = [...this.curated(list.filter((n) => n.sb), 8).map((n) => n.name), ...variants.map((v) => v.tag)];
    const grp = this.groupName(); const outbounds = [];
    if (tags.length) outbounds.push(
      { type: 'selector', tag: grp, outbounds: ['Auto', ...tags, ...variants.map((v) => v.tag)], default: 'Auto' },
      { type: 'urltest', tag: 'Auto', outbounds: auto.length ? auto : tags, url: 'http://cp.cloudflare.com/generate_204', interval: this.cfg.anti.autoInterval, tolerance: 150, idle_timeout: '30m', interrupt_exist_connections: true });
    outbounds.push(...obs, ...variants, { type: 'direct', tag: 'direct' });
    const doc = { log: { level: 'warn' }, outbounds }; if (endpoints.length) doc.endpoints = endpoints;
    return JSON.stringify(doc, null, 2);
  }
}
const isLocalHost = (h) => { const c = String(h || '').toLowerCase().trim(); return !c || c === 'localhost' || c === '::1' || c === '0.0.0.0' || c.startsWith('127.'); };

// ====================================================================
//  Traffic meter. Instead of a JS callback per data chunk (the old design: 3 object updates per chunk,
//  per direction), it samples the sockets' own byte counters every 2 s and once more when they close.
// ====================================================================
const Traffic = (() => {
  const KEYS = TRAFFIC_KEYS; const norm = (l) => (KEYS.includes(l) ? l : 'Other');
  const utcDay = (d = new Date()) => d.toISOString().slice(0, 10); const utcMonth = (d = new Date()) => d.toISOString().slice(0, 7);
  let file = null; let st = null; let dirty = false; let lastSave = 0; let writable = false; let timer = null;
  const tracked = new Set(); const active = {}; const warned = {}; const live = { up: 0, down: 0 }; const samples = [];
  const fresh = () => ({ v: 1, since: new Date().toISOString(), allTime: {}, day: { key: utcDay(), per: {} }, month: { key: utcMonth(), per: {}, baseBytes: 0 } });
  const bump = (b, k, up, down) => { const e = b[k] || (b[k] = { up: 0, down: 0 }); e.up += up; e.down += down; };
  const sum = (per) => { let up = 0; let down = 0; for (const k of Object.keys(per || {})) { up += per[k].up || 0; down += per[k].down || 0; } return { up, down, total: up + down }; };
  const limitBytes = () => { const g = parseFloat(E('TRAFFIC_LIMIT_GB') || ''); return Number.isFinite(g) && g > 0 ? g * GIB : 0; };
  function roll() {
    if (!st) return; const d = utcDay(); const m = utcMonth();
    if (st.day.key !== d) { st.day = { key: d, per: {} }; dirty = true; }
    if (st.month.key !== m) { st.month = { key: m, per: {}, baseBytes: 0 }; dirty = true; delete warned.p80; delete warned.p100; }
  }
  function add(label, up, down) { if (!st || (!up && !down)) return; const k = norm(label); bump(st.allTime, k, up, down); bump(st.day.per, k, up, down); bump(st.month.per, k, up, down); live.up += up; live.down += down; dirty = true; }
  function flushRec(r) { const dr = r.sock.bytesRead - r.r; const dw = r.sock.bytesWritten - r.w; r.r += dr; r.w += dw; if (dr > 0 || dw > 0) add(r.k, dr, dw); }
  function save() { if (!file || !st) return; writable = writeFileAtomic(file, JSON.stringify(st), 0o600); if (writable) { dirty = false; lastSave = Date.now(); } }
  function checkLimit() {
    const lim = limitBytes(); if (!lim) return; const used = sum(st.month.per).total + (st.month.baseBytes || 0); const pct = used / lim * 100;
    if (pct >= 100 && !warned.p100) { warned.p100 = warned.p80 = 1; Logger.warn('Traffic: 100% of TRAFFIC_LIMIT_GB used this month (estimate).'); } else if (pct >= 80 && !warned.p80) { warned.p80 = 1; Logger.warn('Traffic: 80% of TRAFFIC_LIMIT_GB used this month (estimate).'); }
  }
  function tick() {
    for (const r of tracked) flushRec(r);
    const now = Date.now(); samples.push({ t: now, up: live.up, down: live.down }); if (samples.length > 4) samples.shift();
    roll(); if (dirty && now - lastSave > 30000) { save(); checkLimit(); }
  }
  return {
    KEYS,
    init(f) {
      file = f; st = readJson(f, null); if (!st || st.v !== 1) st = fresh();
      st.allTime = st.allTime || {}; st.day = st.day || { key: utcDay(), per: {} }; st.month = st.month || { key: utcMonth(), per: {}, baseBytes: 0 };
      roll(); save(); timer = setInterval(tick, 2000); if (timer.unref) timer.unref();
    },
    /** Count a duplex socket (bytesRead = client->server upload, bytesWritten = download). */
    track(label, sock) {
      const k = norm(label); const r = { k, sock, r: sock.bytesRead || 0, w: sock.bytesWritten || 0, done: false };
      r.r = 0; r.w = 0; tracked.add(r); active[k] = (active[k] || 0) + 1;
      const fin = () => { if (r.done) return; r.done = true; flushRec(r); tracked.delete(r); active[k] = Math.max(0, (active[k] || 1) - 1); };
      sock.once('close', fin); return r;
    },
    add, save,
    open(label) { const k = norm(label); active[k] = (active[k] || 0) + 1; let d = false; return () => { if (!d) { d = true; active[k] = Math.max(0, (active[k] || 1) - 1); } }; },
    reset() { st = fresh(); delete warned.p80; delete warned.p100; save(); },
    setMonthUsedGB(gb) { roll(); st.month.baseBytes = Math.round(gb * GIB) - sum(st.month.per).total; dirty = true; save(); checkLimit(); },
    totals() { if (!st) return { up: 0, down: 0 }; const m = sum(st.month.per); return { up: m.up, down: m.down, limit: limitBytes(), used: m.total + (st.month.baseBytes || 0) }; },
    snapshot() {
      if (!st) return { ok: false };
      roll(); let upBps = 0; let downBps = 0;
      if (samples.length >= 2) { const a = samples[0]; const b = samples[samples.length - 1]; const dt = (b.t - a.t) / 1000; if (dt > 0) { upBps = (b.up - a.up) / dt; downBps = (b.down - a.down) / dt; } }
      const month = sum(st.month.per); const base = st.month.baseBytes || 0; const lim = limitBytes(); const used = month.total + base;
      const n = new Date(); const next = new Date(Date.UTC(n.getUTCFullYear(), n.getUTCMonth() + 1, 1));
      return {
        ok: true, keys: KEYS, now: n.toISOString(), since: st.since, persisted: writable,
        day: { key: st.day.key, per: st.day.per, ...sum(st.day.per) }, month: { key: st.month.key, per: st.month.per, ...month, baseBytes: base, used, resetsAt: next.toISOString() },
        allTime: { per: st.allTime, ...sum(st.allTime) }, live: { upBps, downBps }, active: { ...active },
        limit: lim ? { bytes: lim, used, remaining: Math.max(0, lim - used), pct: used / lim * 100, level: used >= lim ? 'over' : used >= lim * 0.8 ? 'warn' : 'ok' } : null
      };
    }
  };
})();

// ====================================================================
//  Embedded panel UI (generated from ui/*)
// ====================================================================
const UI_ASSETS = {"panel.html":"<!doctype html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n<meta name=\"viewport\" content=\"width=device-width,initial-scale=1\">\n<meta name=\"robots\" content=\"noindex,nofollow\">\n<meta name=\"color-scheme\" content=\"light dark\">\n<meta name=\"gate-base\" content=\"{{BASE}}\">\n<title>{{BRAND}}</title>\n<link rel=\"stylesheet\" href=\"{{BASE}}/_/app.css\">\n</head>\n<body>\n<header class=\"top\">\n  <div class=\"brand\"><svg viewBox=\"0 0 48 48\" width=\"26\" height=\"26\" aria-hidden=\"true\"><path d=\"M24 4 7 11v12c0 11 7 18 17 21 10-3 17-10 17-21V11z\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"3\" stroke-linejoin=\"round\"/><path d=\"M17 24l5 5 9-10\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"3\" stroke-linecap=\"round\" stroke-linejoin=\"round\"/></svg><span id=\"brandName\">{{BRAND}}</span></div>\n  <div class=\"top-actions\">\n    <button class=\"icon-btn\" id=\"btnLang\" type=\"button\" title=\"Language / زبان\">EN</button>\n    <button class=\"icon-btn\" id=\"btnTheme\" type=\"button\" title=\"Theme\">◐</button>\n    <a class=\"icon-btn\" id=\"btnOut\" href=\"{{BASE}}/logout\" data-i18n-title=\"signout\">⎋</a>\n  </div>\n</header>\n\n<main class=\"wrap\">\n  <section class=\"grid stats\" id=\"stats\" aria-live=\"polite\"></section>\n\n  <section class=\"card feature\" id=\"prefixCard\">\n    <div class=\"card-h\"><h2 data-i18n=\"prefixTitle\">Node names</h2><span class=\"pill\" data-i18n=\"liveEdit\">live edit</span></div>\n    <p class=\"muted\" data-i18n=\"prefixHelp\">Every config name is built as prefix + protocol. Change the prefix here and all subscriptions use the new names immediately.</p>\n    <div class=\"row\">\n      <label class=\"grow\"><span class=\"lbl\" data-i18n=\"prefixLabel\">Node name prefix</span>\n        <input id=\"prefixInput\" type=\"text\" maxlength=\"60\" autocomplete=\"off\" spellcheck=\"false\" placeholder=\"e.g. MyVPN | \">\n      </label>\n      <button class=\"btn primary\" id=\"prefixSave\" type=\"button\" data-i18n=\"saveApply\">Save &amp; apply</button>\n    </div>\n    <div class=\"muted small\"><span data-i18n=\"prefixCount\">Characters</span>: <span id=\"prefixCount\">0</span>/40 · <span data-i18n=\"prefixTip\">A trailing space or separator such as “ | ” looks best.</span></div>\n    <div class=\"preview\" id=\"prefixPreview\" aria-label=\"preview\"></div>\n  </section>\n\n  <section class=\"card\" id=\"subsCard\">\n    <div class=\"card-h\"><h2 data-i18n=\"subsTitle\">Subscriptions</h2></div>\n    <div id=\"subs\" class=\"stack\"></div>\n    <div class=\"row wrap-row\"><button class=\"btn\" id=\"btnRotateToken\" type=\"button\" data-i18n=\"rotateToken\">Rotate subscription token</button><span class=\"muted small\" data-i18n=\"rotateTokenHelp\">Old subscription URLs stop working immediately.</span></div>\n  </section>\n\n  <section class=\"card\" id=\"nodesCard\">\n    <div class=\"card-h\"><h2 data-i18n=\"nodesTitle\">Configs</h2><span class=\"pill\" id=\"nodeCount\">0</span></div>\n    <div id=\"alerts\" class=\"stack\"></div>\n    <div id=\"nodes\" class=\"grid nodes\"></div>\n  </section>\n\n  <section class=\"card\" id=\"trafficCard\">\n    <div class=\"card-h\"><h2 data-i18n=\"trafficTitle\">Traffic</h2><span class=\"muted small\" id=\"trafficLive\"></span></div>\n    <div id=\"traffic\"></div>\n  </section>\n\n  <section class=\"card\" id=\"tipsCard\">\n    <div class=\"card-h\"><h2 data-i18n=\"tipsTitle\">Stability tips</h2></div>\n    <ul id=\"tips\" class=\"tips\"></ul>\n  </section>\n\n  <section class=\"card\" id=\"secCard\">\n    <div class=\"card-h\"><h2 data-i18n=\"secTitle\">Security</h2></div>\n    <div class=\"grid two\">\n      <form id=\"pwForm\" class=\"stack\" autocomplete=\"off\">\n        <h3 data-i18n=\"changePw\">Change password</h3>\n        <input id=\"pwCur\" type=\"password\" autocomplete=\"current-password\" data-i18n-ph=\"curPw\" placeholder=\"Current password\" required>\n        <input id=\"pwNew\" type=\"password\" autocomplete=\"new-password\" minlength=\"10\" data-i18n-ph=\"newPw\" placeholder=\"New password (10+ characters)\" required>\n        <button class=\"btn\" type=\"submit\" data-i18n=\"changePwBtn\">Update password</button>\n      </form>\n      <div class=\"stack\">\n        <h3 data-i18n=\"sessions\">Sessions &amp; keys</h3>\n        <button class=\"btn\" id=\"btnLogoutAll\" type=\"button\" data-i18n=\"logoutAll\">Sign out everywhere</button>\n        <button class=\"btn danger\" id=\"btnRotateUuid\" type=\"button\" data-i18n=\"rotateUuid\">Rotate UUID (all clients must update)</button>\n        <div class=\"muted small\" id=\"secInfo\"></div>\n      </div>\n    </div>\n  </section>\n</main>\n\n<footer class=\"foot\"><span id=\"footInfo\"></span></footer>\n\n<dialog id=\"qrDlg\"><div class=\"qr-box\"><div id=\"qrImg\"></div><p class=\"qr-name\" id=\"qrName\"></p><button class=\"btn\" id=\"qrClose\" type=\"button\" data-i18n=\"close\">Close</button></div></dialog>\n<dialog id=\"textDlg\"><div class=\"text-box\"><textarea id=\"textArea\" readonly rows=\"14\"></textarea><div class=\"row\"><button class=\"btn primary\" id=\"textCopy\" type=\"button\" data-i18n=\"copy\">Copy</button><button class=\"btn\" id=\"textClose\" type=\"button\" data-i18n=\"close\">Close</button></div></div></dialog>\n<div id=\"toast\" class=\"toast\" role=\"status\" aria-live=\"polite\"></div>\n<script src=\"{{BASE}}/_/qr.js\"></script>\n<script src=\"{{BASE}}/_/app.js\"></script>\n</body>\n</html>\n","app.css":":root{\n  --bg:#f4f6fa;--surface:#fff;--surface2:#eef1f7;--border:#dde3ee;--text:#16202e;--muted:#5d6b80;\n  --accent:#2f6bff;--accent-ink:#fff;--ok:#12a36b;--warn:#c98a00;--danger:#d63b4a;--shadow:0 1px 2px rgba(20,30,50,.06),0 8px 24px rgba(20,30,50,.06);\n  --radius:14px;--mono:ui-monospace,SFMono-Regular,Menlo,Consolas,monospace;\n  --sans:system-ui,-apple-system,\"Segoe UI\",Roboto,\"Helvetica Neue\",Tahoma,\"Noto Sans Arabic\",sans-serif;\n}\n@media (prefers-color-scheme:dark){:root:not([data-theme=\"light\"]){\n  --bg:#0c111b;--surface:#141b29;--surface2:#1b2436;--border:#26314a;--text:#e6ebf5;--muted:#94a1ba;--accent:#5b8cff;--accent-ink:#06101f;\n  --ok:#35c98e;--warn:#e5b038;--danger:#ff6b7a;--shadow:0 1px 2px rgba(0,0,0,.3),0 10px 30px rgba(0,0,0,.28)}}\n:root[data-theme=\"dark\"]{--bg:#0c111b;--surface:#141b29;--surface2:#1b2436;--border:#26314a;--text:#e6ebf5;--muted:#94a1ba;--accent:#5b8cff;--accent-ink:#06101f;--ok:#35c98e;--warn:#e5b038;--danger:#ff6b7a;--shadow:0 1px 2px rgba(0,0,0,.3),0 10px 30px rgba(0,0,0,.28)}\n[hidden]{display:none!important}\n.tips{margin:0;padding-inline-start:1.3em;display:grid;gap:9px;font-size:.9rem}\n.tips code{font-family:var(--mono);font-size:.82rem;background:var(--surface2);border:1px solid var(--border);border-radius:6px;padding:1px 6px}\n*{box-sizing:border-box}\nhtml{-webkit-text-size-adjust:100%}\nbody{margin:0;background:var(--bg);color:var(--text);font:15px/1.5 var(--sans);min-height:100vh}\nh1,h2,h3{margin:0;line-height:1.25}\nh2{font-size:1.05rem;letter-spacing:.01em}h3{font-size:.95rem}\na{color:var(--accent)}\n.muted{color:var(--muted)}.small{font-size:.82rem}\n.mono{font-family:var(--mono);font-size:.82rem;word-break:break-all}\n.top{position:sticky;top:0;z-index:5;display:flex;align-items:center;justify-content:space-between;padding:10px clamp(14px,4vw,32px);background:color-mix(in srgb,var(--bg) 88%,transparent);backdrop-filter:blur(10px);border-bottom:1px solid var(--border)}\n.brand{display:flex;align-items:center;gap:10px;font-weight:700;color:var(--accent)}\n.brand span{color:var(--text)}\n.top-actions{display:flex;gap:8px}\n.icon-btn{display:inline-grid;place-items:center;min-width:38px;height:38px;padding:0 10px;border:1px solid var(--border);border-radius:10px;background:var(--surface);color:var(--text);font:600 .85rem var(--sans);cursor:pointer;text-decoration:none}\n.icon-btn:hover{border-color:var(--accent)}\n.wrap{max-width:1100px;margin:0 auto;padding:20px clamp(14px,4vw,32px) 40px;display:grid;gap:18px}\n.card{background:var(--surface);border:1px solid var(--border);border-radius:var(--radius);padding:18px;box-shadow:var(--shadow)}\n.card.feature{border-color:color-mix(in srgb,var(--accent) 45%,var(--border));background:linear-gradient(180deg,color-mix(in srgb,var(--accent) 7%,var(--surface)),var(--surface) 70%)}\n.card-h{display:flex;align-items:center;justify-content:space-between;gap:10px;margin-bottom:12px}\n.pill{font-size:.72rem;padding:2px 9px;border-radius:99px;background:var(--surface2);color:var(--muted);border:1px solid var(--border);white-space:nowrap}\n.pill.ok{color:var(--ok)}.pill.warn{color:var(--warn)}.pill.bad{color:var(--danger)}\n.grid{display:grid;gap:12px}\n.grid.stats{grid-template-columns:repeat(auto-fit,minmax(160px,1fr))}\n.grid.nodes{grid-template-columns:repeat(auto-fill,minmax(290px,1fr))}\n.grid.two{grid-template-columns:repeat(auto-fit,minmax(260px,1fr));gap:22px}\n.stack{display:grid;gap:10px}\n.stat{background:var(--surface);border:1px solid var(--border);border-radius:var(--radius);padding:14px;box-shadow:var(--shadow)}\n.stat .k{font-size:.74rem;text-transform:uppercase;letter-spacing:.06em;color:var(--muted)}\n.stat .v{font-size:1.35rem;font-weight:700;margin-top:2px}\n.stat .s{font-size:.8rem;color:var(--muted);min-height:1.2em}\n.bar{height:6px;border-radius:9px;background:var(--surface2);overflow:hidden;margin-top:8px}\n.bar>i{display:block;height:100%;width:0;background:var(--accent);border-radius:9px;transition:width .4s}\n.bar.warn>i{background:var(--warn)}.bar.bad>i{background:var(--danger)}\n.dot{display:inline-block;width:9px;height:9px;border-radius:50%;background:var(--muted);margin-inline-end:6px}\n.dot.ok{background:var(--ok)}.dot.warn{background:var(--warn)}.dot.bad{background:var(--danger)}\n.row{display:flex;gap:10px;align-items:flex-end}\n.row.wrap-row{flex-wrap:wrap;align-items:center;margin-top:12px}\n.grow{flex:1}\n.lbl{display:block;font-size:.8rem;color:var(--muted);margin-bottom:5px}\ninput[type=text],input[type=password],input[type=number],textarea{width:100%;padding:11px 12px;border:1px solid var(--border);border-radius:10px;background:var(--surface2);color:var(--text);font:inherit}\ninput:focus,textarea:focus,button:focus-visible,a:focus-visible{outline:2px solid var(--accent);outline-offset:1px}\ntextarea{font-family:var(--mono);font-size:.8rem;resize:vertical}\n.btn{display:inline-flex;align-items:center;justify-content:center;gap:6px;padding:10px 16px;border:1px solid var(--border);border-radius:10px;background:var(--surface2);color:var(--text);font:600 .88rem var(--sans);cursor:pointer;white-space:nowrap}\n.btn:hover{border-color:var(--accent)}\n.btn.primary{background:var(--accent);border-color:var(--accent);color:var(--accent-ink)}\n.btn.primary:hover{filter:brightness(1.07)}\n.btn.danger{color:var(--danger);border-color:color-mix(in srgb,var(--danger) 45%,var(--border))}\n.btn.sm{padding:6px 11px;font-size:.78rem}\n.btn[disabled]{opacity:.55;cursor:wait}\n.preview{display:flex;flex-wrap:wrap;gap:8px;margin-top:12px}\n.chip{padding:5px 11px;border-radius:99px;background:var(--surface2);border:1px solid var(--border);font-size:.82rem;max-width:100%;overflow:hidden;text-overflow:ellipsis;white-space:pre}\n.sub{display:grid;grid-template-columns:110px 1fr auto;gap:10px;align-items:center;padding:10px;border:1px solid var(--border);border-radius:12px;background:var(--surface2)}\n.sub .n{font-weight:600;font-size:.88rem}\n.sub .u{font-family:var(--mono);font-size:.76rem;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;direction:ltr;text-align:left;color:var(--muted)}\n.sub .a{display:flex;gap:6px}\n.node{display:grid;gap:8px;padding:14px;border:1px solid var(--border);border-radius:12px;background:var(--surface2)}\n.node .t{font-weight:700;overflow-wrap:anywhere}\n.node .d{font-size:.8rem;color:var(--muted)}\n.node .b{display:flex;gap:6px;flex-wrap:wrap}\n.node .nt{font-size:.76rem;color:var(--muted)}\n.alert{padding:10px 12px;border-radius:10px;border:1px solid var(--border);background:var(--surface2);font-size:.85rem}\n.alert.warn{border-color:color-mix(in srgb,var(--warn) 60%,var(--border))}\n.alert.bad{border-color:color-mix(in srgb,var(--danger) 60%,var(--border))}\ntable{width:100%;border-collapse:collapse;font-size:.85rem}\nth,td{padding:7px 8px;text-align:start;border-bottom:1px solid var(--border)}\nth{color:var(--muted);font-weight:600;font-size:.76rem;text-transform:uppercase;letter-spacing:.05em}\ntd.num,th.num{text-align:end;font-variant-numeric:tabular-nums}\n.tbl-wrap{overflow-x:auto}\n.totals{display:grid;grid-template-columns:repeat(auto-fit,minmax(150px,1fr));gap:10px;margin-bottom:14px}\n.foot{text-align:center;color:var(--muted);font-size:.78rem;padding:0 0 24px}\ndialog{border:1px solid var(--border);border-radius:16px;background:var(--surface);color:var(--text);padding:18px;max-width:min(92vw,520px);box-shadow:var(--shadow)}\ndialog::backdrop{background:rgba(5,10,20,.6)}\n.qr-box{display:grid;gap:12px;justify-items:center}\n#qrImg svg{width:min(78vw,300px);height:auto;border-radius:8px;display:block}\n.qr-name{margin:0;font-size:.85rem;color:var(--muted);text-align:center;overflow-wrap:anywhere;max-width:300px}\n.text-box{display:grid;gap:10px;min-width:min(80vw,460px)}\n.toast{position:fixed;inset-inline:0;bottom:22px;margin:auto;width:fit-content;max-width:90vw;padding:10px 16px;border-radius:12px;background:var(--text);color:var(--bg);font-size:.88rem;opacity:0;transform:translateY(12px);transition:.25s;pointer-events:none;z-index:20}\n.toast.show{opacity:1;transform:none}\n/* ---- login ---- */\nbody.auth{display:grid;place-items:center;padding:20px}\n.auth-card{width:min(420px,100%);background:var(--surface);border:1px solid var(--border);border-radius:20px;padding:30px 26px;box-shadow:var(--shadow);display:grid;gap:14px;text-align:center}\n.auth-card .logo{color:var(--accent);display:grid;place-items:center}\n.auth-card form{display:grid;gap:14px;text-align:start}\n.auth-card label{display:grid;gap:6px;font-size:.84rem;color:var(--muted)}\n.auth-card .lead{display:block;background:none;border:0;padding:0;color:var(--muted);font-size:.9rem}\n.auth-card .en{display:block}.auth-card .fa{display:block;font-size:.92em}\n.auth-card .btn{width:100%;padding:12px}\n@media (max-width:560px){.sub{grid-template-columns:1fr}.sub .a{justify-content:flex-start}.row{flex-direction:column;align-items:stretch}}\n","app.js":"(function () {\n  'use strict';\n  var BASE = document.querySelector('meta[name=\"gate-base\"]').content;\n  var $ = function (id) { return document.getElementById(id); };\n  var S = null;               // last status\n  var prefixDirty = false;\n\n  // ---------------- i18n ----------------\n  var T = {\n    en: { tipsTitle: 'Stability tips (heavy DPI)', tip1: 'In sing-box, Hiddify or Clash use the “Auto” group: it re-tests the best nodes every few minutes and moves you off a node the moment it gets cut.', tip2: 'v2rayNG / v2rayN: enable Fragment with packets “tlshello”, length 10-30, interval 10-20. If it stops working on your ISP, try packets “1-1”, or length 1-5 with interval 1-5.', tip3: 'sing-box / Hiddify get ready-made [frag], [rec] and [frag+rec] variants of the best nodes; Auto keeps whichever one works right now.', tip4: 'If a REALITY node dies for hours, do not keep retrying it: switch to an XHTTP-Reality variant (PacketUp / StreamUp) or a CDN node.', tip5: 'Keep the apps updated (Xray core 26+, sing-box 1.14+). Old cores ignore the newer settings in these links.', tip6: 'Video calls (Google Meet, WhatsApp) slow to join? They run on UDP: prefer the Hysteria2 node, or WireGuard if you enabled it. If another VPN that uses UDP (such as IKEv2) works for you, your network passes UDP. The Clash profile also refuses QUIC so browsers fall back to TCP at once.', tip7: 'Slow upload? Set the MTU of the app\\'s VPN/TUN mode to 1280–1400 (an MTU that is too large causes slow uploads and stalls). Only if you know your real line speeds, set HY2_CLIENT_UP_MBPS and HY2_CLIENT_DOWN_MBPS on the server: they make Hysteria2 hold that rate even on a throttled link, but wrong values make it slower.', signout: 'Sign out', prefixTitle: 'Node names', liveEdit: 'live edit', prefixHelp: 'Every config name is built as prefix + protocol. Change the prefix here and all subscriptions use the new names immediately.', prefixLabel: 'Node name prefix', saveApply: 'Save & apply', prefixCount: 'Characters', prefixTip: 'A trailing space or separator such as “ | ” looks best.', subsTitle: 'Subscriptions', rotateToken: 'Rotate subscription token', rotateTokenHelp: 'Old subscription URLs stop working immediately.', nodesTitle: 'Configs', trafficTitle: 'Traffic', secTitle: 'Security', changePw: 'Change password', curPw: 'Current password', newPw: 'New password (10+ characters)', changePwBtn: 'Update password', sessions: 'Sessions & keys', logoutAll: 'Sign out everywhere', rotateUuid: 'Rotate UUID (all clients must update)', close: 'Close', copy: 'Copy', copied: 'Copied', copyLink: 'Copy link', qr: 'QR', json: 'sing-box JSON', saved: 'Saved — names updated', failed: 'Request failed', status: 'Status', uptime: 'Uptime', server: 'Server', memory: 'Memory', cpu: 'CPU', conns: 'Connections', engines: 'Engines', today: 'Today', month: 'This month', all: 'All time', up: 'Upload', down: 'Download', total: 'Total', proto: 'Protocol', live: 'Live', confirmToken: 'Rotate the token? Old subscription URLs will stop working.', confirmUuid: 'Rotate the UUID? Every client must re-import the subscription.', confirmLogout: 'Sign out of all sessions?', pwDone: 'Password updated', pwBad: 'Wrong current password or too short', v2ray: 'V2Ray / Base64', clash: 'Clash Meta', singbox: 'sing-box', wg: 'WireGuard', noNodes: 'No configs are available. Check the engines and the log.', plainWarn: 'This link carries no transport encryption.', udp: 'UDP', pinned: 'Certificate pinned in links', notPinned: 'Self-signed certificate is not pinned (LINK_ALLOW_INSECURE=true): clients can be impersonated.', degraded: 'Some protocols were disabled by the engine', crashes: 'Recent restarts', pressure: 'Memory pressure: new connections are being limited', limit: 'Monthly limit', open: 'open', cap: 'cap', secure: 'secure', insecure: 'no TLS', version: 'Node', platform: 'Platform', reset: 'Reset counters', setUsed: 'Set used GB', tooLarge: 'Too long for a QR code — copy the link instead', engineRunning: 'running', engineDown: 'down' },\n    fa: { tipsTitle: 'نکات پایداری (فیلترینگ شدید)', tip1: 'در sing-box، هیدیفای یا کلش از گروه «Auto» استفاده کنید: چند دقیقه یک‌بار بهترین نودها را دوباره تست می‌کند و همین که نودی قطع شود شما را جابه‌جا می‌کند.', tip2: 'v2rayNG / v2rayN: Fragment را با packets برابر «tlshello»، طول 10-30 و interval برابر 10-20 فعال کنید. اگر روی اینترنت شما کار نکرد، packets را «1-1» یا طول 1-5 و interval 1-5 امتحان کنید.', tip3: 'در sing-box و هیدیفای نسخه‌های آمادهٔ [frag]، [rec] و [frag+rec] از بهترین نودها داده می‌شود؛ Auto همانی را نگه می‌دارد که الان کار می‌کند.', tip4: 'اگر نود REALITY ساعت‌ها قطع شد مدام دوباره امتحانش نکنید: به یکی از نسخه‌های XHTTP-Reality (PacketUp / StreamUp) یا یک نود CDN بروید.', tip5: 'برنامه‌ها را به‌روز نگه دارید (هستهٔ Xray نسخهٔ 26 به بعد، sing-box نسخهٔ 1.14 به بعد). هسته‌های قدیمی تنظیمات جدید این لینک‌ها را نادیده می‌گیرند.', tip6: 'تماس تصویری (گوگل میت، واتس‌اپ) دیر وصل می‌شود؟ این‌ها روی UDP کار می‌کنند: نود Hysteria2 یا (اگر فعال کرده‌اید) وایرگارد را انتخاب کنید. اگر VPN دیگری که از UDP استفاده می‌کند (مثل IKEv2) برایتان کار می‌کند، یعنی اینترنت شما UDP را عبور می‌دهد. پروفایل Clash همچنین QUIC را رد می‌کند تا مرورگر فوراً به TCP برگردد.', tip7: 'آپلود کند است؟ MTU حالت VPN/TUN برنامه را روی ۱۲۸۰ تا ۱۴۰۰ بگذارید (MTU زیاد باعث آپلود کند و گیر کردن می‌شود). فقط اگر سرعت واقعی خط را می‌دانید، HY2_CLIENT_UP_MBPS و HY2_CLIENT_DOWN_MBPS را روی سرور تنظیم کنید: Hysteria2 را حتی روی خط محدودشده روی همان سرعت نگه می‌دارند، اما مقدار اشتباه آن را کندتر می‌کند.', signout: 'خروج', prefixTitle: 'نام کانفیگ‌ها', liveEdit: 'ویرایش زنده', prefixHelp: 'نام هر کانفیگ از «پیشوند + پروتکل» ساخته می‌شود. پیشوند را اینجا عوض کنید؛ همهٔ اشتراک‌ها فوراً نام جدید می‌گیرند.', prefixLabel: 'پیشوند نام کانفیگ', saveApply: 'ذخیره و اعمال', prefixCount: 'تعداد کاراکتر', prefixTip: 'یک فاصله یا جداکننده مثل « | » در انتها بهتر دیده می‌شود.', subsTitle: 'اشتراک‌ها', rotateToken: 'تعویض توکن اشتراک', rotateTokenHelp: 'لینک‌های قبلی فوراً از کار می‌افتند.', nodesTitle: 'کانفیگ‌ها', trafficTitle: 'ترافیک', secTitle: 'امنیت', changePw: 'تغییر رمز عبور', curPw: 'رمز فعلی', newPw: 'رمز جدید (حداقل ۱۰ کاراکتر)', changePwBtn: 'به‌روزرسانی رمز', sessions: 'نشست‌ها و کلیدها', logoutAll: 'خروج از همهٔ دستگاه‌ها', rotateUuid: 'تعویض UUID (همهٔ کاربران باید به‌روز کنند)', close: 'بستن', copy: 'کپی', copied: 'کپی شد', copyLink: 'کپی لینک', qr: 'QR', json: 'JSON سینگ‌باکس', saved: 'ذخیره شد — نام‌ها به‌روز شدند', failed: 'درخواست ناموفق بود', status: 'وضعیت', uptime: 'مدت فعالیت', server: 'سرور', memory: 'حافظه', cpu: 'پردازنده', conns: 'اتصال‌ها', engines: 'موتورها', today: 'امروز', month: 'این ماه', all: 'کل', up: 'آپلود', down: 'دانلود', total: 'مجموع', proto: 'پروتکل', live: 'لحظه‌ای', confirmToken: 'توکن عوض شود؟ لینک‌های قبلی از کار می‌افتند.', confirmUuid: 'UUID عوض شود؟ همهٔ کاربران باید اشتراک را دوباره وارد کنند.', confirmLogout: 'از همهٔ نشست‌ها خارج شوید؟', pwDone: 'رمز به‌روز شد', pwBad: 'رمز فعلی اشتباه است یا کوتاه است', v2ray: 'V2Ray / Base64', clash: 'Clash Meta', singbox: 'sing-box', wg: 'وایرگارد', noNodes: 'کانفیگی در دسترس نیست. موتورها و لاگ را بررسی کنید.', plainWarn: 'این لینک رمزنگاری انتقال ندارد.', udp: 'UDP', pinned: 'گواهی در لینک‌ها پین شده است', notPinned: 'گواهی خودامضا پین نشده (LINK_ALLOW_INSECURE=true): امکان جعل سرور وجود دارد.', degraded: 'برخی پروتکل‌ها توسط موتور غیرفعال شدند', crashes: 'ریستارت‌های اخیر', pressure: 'فشار حافظه: اتصال‌های جدید محدود شده‌اند', limit: 'سقف ماهانه', open: 'باز', cap: 'سقف', secure: 'امن', insecure: 'بدون TLS', version: 'نود', platform: 'پلتفرم', reset: 'صفر کردن شمارنده‌ها', setUsed: 'ثبت مصرف (GB)', tooLarge: 'برای QR بیش از حد طولانی است — لینک را کپی کنید', engineRunning: 'فعال', engineDown: 'خاموش' }\n  };\n  var lang = localStorage.getItem('gate.lang') || (/^fa/i.test(navigator.language) ? 'fa' : 'en');\n  var t = function (k) { return (T[lang] && T[lang][k]) || T.en[k] || k; };\n  function applyLang() {\n    document.documentElement.lang = lang; document.documentElement.dir = lang === 'fa' ? 'rtl' : 'ltr';\n    $('btnLang').textContent = lang === 'fa' ? 'EN' : 'فا';\n    document.querySelectorAll('[data-i18n]').forEach(function (e) { e.textContent = t(e.getAttribute('data-i18n')); });\n    document.querySelectorAll('[data-i18n-ph]').forEach(function (e) { e.placeholder = t(e.getAttribute('data-i18n-ph')); });\n    document.querySelectorAll('[data-i18n-title]').forEach(function (e) { e.title = t(e.getAttribute('data-i18n-title')); });\n  }\n\n  // ---------------- helpers ----------------\n  function h(tag, attrs) {\n    var e = document.createElement(tag); attrs = attrs || {};\n    Object.keys(attrs).forEach(function (k) { if (k === 'class') e.className = attrs[k]; else if (k === 'text') e.textContent = attrs[k]; else if (k.slice(0, 2) === 'on') e.addEventListener(k.slice(2), attrs[k]); else e.setAttribute(k, attrs[k]); });\n    for (var i = 2; i < arguments.length; i++) { var c = arguments[i]; if (c === null || c === undefined || c === false) continue; e.appendChild(typeof c === 'string' ? document.createTextNode(c) : c); }\n    return e;\n  }\n  function clear(e) { while (e.firstChild) e.removeChild(e.firstChild); return e; }\n  function fmtBytes(n) { n = Number(n) || 0; var u = ['B', 'KB', 'MB', 'GB', 'TB']; var i = 0; while (n >= 1024 && i < 4) { n /= 1024; i++; } return (i ? n.toFixed(n < 10 ? 2 : 1) : String(Math.round(n))) + ' ' + u[i]; }\n  function fmtRate(n) { return fmtBytes(n) + '/s'; }\n  function fmtDur(s) { var d = Math.floor(s / 86400); var hh = Math.floor(s % 86400 / 3600); var m = Math.floor(s % 3600 / 60); return (d ? d + 'd ' : '') + (hh || d ? hh + 'h ' : '') + m + 'm'; }\n  var toastT; function toast(msg) { var e = $('toast'); e.textContent = msg; e.classList.add('show'); clearTimeout(toastT); toastT = setTimeout(function () { e.classList.remove('show'); }, 2200); }\n  function api(path, opt) {\n    opt = opt || {}; var init = { method: opt.method || 'GET', credentials: 'same-origin', headers: { 'X-Gate-Req': '1' } };\n    if (opt.body !== undefined) { init.headers['Content-Type'] = 'application/json'; init.body = JSON.stringify(opt.body); }\n    return fetch(BASE + '/api/' + path, init).then(function (r) { if (r.status === 401) { location.href = BASE + '/login'; throw new Error('auth'); } return r.json().catch(function () { return { ok: false }; }); });\n  }\n  function copy(text) {\n    var done = function () { toast(t('copied')); };\n    if (navigator.clipboard && window.isSecureContext) return navigator.clipboard.writeText(text).then(done, function () { legacyCopy(text); done(); });\n    legacyCopy(text); done();\n  }\n  function legacyCopy(text) { var a = h('textarea'); a.value = text; a.setAttribute('readonly', ''); a.className = 'mono'; document.body.appendChild(a); a.select(); try { document.execCommand('copy'); } catch (e) { /* ignore */ } document.body.removeChild(a); }\n  function sanitize(v) { v = String(v || '').normalize('NFC').replace(/[\\u0000-\\u001f\\u007f-\\u009f\\u200e\\u200f\\u202a-\\u202e\\u2066-\\u2069\\ufeff#]/g, '').replace(/\\s+/g, ' ').replace(/^ /, ''); return Array.from(v).slice(0, 40).join(''); }\n\n  // ---------------- QR / text dialogs ----------------\n  function showQr(text, name) {\n    var svg = null;\n    for (var lv of ['M', 'L']) { try { var q = qrcode(0, lv); q.addData(text); q.make(); svg = q.createSvgTag({ cellSize: 5, margin: 3, scalable: true }); break; } catch (e) { svg = null; } }\n    if (!svg) return toast(t('tooLarge'));\n    var doc = new DOMParser().parseFromString(svg, 'image/svg+xml'); var el = doc.documentElement; el.removeAttribute('width'); el.removeAttribute('height');\n    clear($('qrImg')).appendChild(document.importNode(el, true)); $('qrName').textContent = name || ''; $('qrDlg').showModal();\n  }\n  function showText(text) { $('textArea').value = text; $('textDlg').showModal(); }\n\n  // ---------------- renderers ----------------\n  function stat(k, v, s, pct) {\n    var e = h('div', { class: 'stat' }, h('div', { class: 'k', text: k }), h('div', { class: 'v', text: v }), h('div', { class: 's', text: s || '' }));\n    if (pct !== undefined) { var b = h('div', { class: 'bar' + (pct > 90 ? ' bad' : pct > 75 ? ' warn' : '') }); var i = h('i'); i.style.width = Math.min(100, Math.max(0, pct)) + '%'; b.appendChild(i); e.appendChild(b); }\n    return e;\n  }\n  function renderStats(s) {\n    var r = s.resources || {}; var box = clear($('stats'));\n    var eng = s.engines || {}; var names = Object.keys(eng); var okN = names.filter(function (n) { return eng[n].running; }).length;\n    var st = h('div', { class: 'stat' }, h('div', { class: 'k', text: t('engines') }), h('div', { class: 'v' }, h('span', { class: 'dot ' + (names.length && okN === names.length ? 'ok' : okN ? 'warn' : 'bad') }), okN + '/' + names.length));\n    st.appendChild(h('div', { class: 's', text: names.map(function (n) { return n + (eng[n].running ? '' : ' ✕'); }).join(' · ') }));\n    box.appendChild(st);\n    box.appendChild(stat(t('uptime'), fmtDur(s.uptime), t('platform') + ': ' + s.platform + ' · ' + t('version') + ' ' + s.node));\n    box.appendChild(stat(t('server'), s.host + ':' + s.port, s.edge ? 'TLS edge' : 'direct'));\n    if (r.memLimitMb) box.appendChild(stat(t('memory'), (r.workingSetMb || 0) + ' / ' + r.memLimitMb + ' MB', 'panel ' + (r.nodeRssMb || 0) + ' MB · heap ' + (r.heapUsedMb || 0) + ' MB', (r.workingSetMb || 0) / r.memLimitMb * 100));\n    var ec = 0; Object.keys(r.engines || {}).forEach(function (n) { ec += r.engines[n].cpu || 0; });\n    box.appendChild(stat(t('cpu'), Math.round((r.nodeCpu || 0) + ec) + '%', 'panel ' + (r.nodeCpu || 0) + '% · engines ' + ec + '% · lag ' + (r.loopLagMs || 0) + ' ms'));\n    if (r.conns) box.appendChild(stat(t('conns'), r.conns.open + ' ' + t('open'), t('cap') + ' ' + r.conns.cap, r.conns.open / r.conns.cap * 100));\n  }\n  function nodeNames(prefix) { return (S ? S.nodes : []).map(function (n) { return prefix + n.type; }); }\n  function renderPreview() {\n    var p = sanitize($('prefixInput').value); var box = clear($('prefixPreview'));\n    nodeNames(p).slice(0, 6).forEach(function (n) { box.appendChild(h('span', { class: 'chip', text: n })); });\n    $('prefixCount').textContent = Array.from(p).length;\n  }\n  function subUrl(path) { return location.origin + BASE + '/' + path + (path === 'wg.conf' ? '' : '') + '?token=' + encodeURIComponent(S.subToken); }\n  function renderSubs(s) {\n    var box = clear($('subs'));\n    var items = [['v2ray', 'sub'], ['clash', 'clash'], ['singbox', 'sb']];\n    if (s.nodes.some(function (n) { return n.wg; })) items.push(['wg', 'wg.conf']);\n    items.forEach(function (it) {\n      var u = subUrl(it[1]);\n      box.appendChild(h('div', { class: 'sub' }, h('div', { class: 'n', text: t(it[0]) }), h('div', { class: 'u', text: u, title: u }),\n        h('div', { class: 'a' }, h('button', { class: 'btn sm', type: 'button', text: t('copy'), onclick: function () { copy(u); } }), h('button', { class: 'btn sm', type: 'button', text: t('qr'), onclick: function () { showQr(u, t(it[0])); } }))));\n    });\n  }\n  function renderNodes(s) {\n    $('nodeCount').textContent = s.nodes.length;\n    var al = clear($('alerts'));\n    if (!s.nodes.length) al.appendChild(h('div', { class: 'alert warn', text: t('noNodes') }));\n    if (s.dropped && s.dropped.length) al.appendChild(h('div', { class: 'alert warn', text: t('degraded') + ': ' + s.dropped.map(function (d) { return d.tag; }).join(', ') }));\n    if (s.resources && s.resources.level && s.resources.level !== 'ok') al.appendChild(h('div', { class: 'alert warn', text: t('pressure') }));\n    if (!s.edge && !s.pinned) al.appendChild(h('div', { class: 'alert warn', text: t('notPinned') }));\n    if (!s.edge && s.insecureLinks) al.appendChild(h('div', { class: 'alert warn', text: t('notPinned') }));\n    var box = clear($('nodes'));\n    s.nodes.forEach(function (n) {\n      var badges = h('div', { class: 'b' }, h('span', { class: 'pill ' + (n.secure ? 'ok' : 'warn'), text: n.secure ? t('secure') : t('insecure') }));\n      if (/UDP/.test(n.label)) badges.appendChild(h('span', { class: 'pill', text: t('udp') }));\n      var acts = h('div', { class: 'b' });\n      if (n.uri) { acts.appendChild(h('button', { class: 'btn sm primary', type: 'button', text: t('copyLink'), onclick: function () { copy(n.uri); } })); acts.appendChild(h('button', { class: 'btn sm', type: 'button', text: t('qr'), onclick: function () { showQr(n.uri, n.name); } })); }\n      if (n.sb) acts.appendChild(h('button', { class: 'btn sm', type: 'button', text: t('json'), onclick: function () { showText(n.sb); } }));\n      if (n.wg) acts.appendChild(h('button', { class: 'btn sm', type: 'button', text: 'wg0.conf', onclick: function () { showText(n.wg); } }));\n      box.appendChild(h('div', { class: 'node' }, h('div', { class: 't', text: n.name }), h('div', { class: 'd', text: n.label }), badges, n.note ? h('div', { class: 'nt', text: n.note }) : null, acts));\n    });\n  }\n  function renderTraffic(s) {\n    var tr = s.traffic; var box = clear($('traffic')); if (!tr || !tr.ok) return;\n    $('trafficLive').textContent = '↑ ' + fmtRate(tr.live.upBps) + '   ↓ ' + fmtRate(tr.live.downBps);\n    var tot = h('div', { class: 'totals' });\n    [[t('today'), tr.day], [t('month'), tr.month], [t('all'), tr.allTime]].forEach(function (x) { tot.appendChild(stat(x[0], fmtBytes(x[1].total), '↑ ' + fmtBytes(x[1].up) + '  ↓ ' + fmtBytes(x[1].down))); });\n    if (tr.limit) tot.appendChild(stat(t('limit'), Math.round(tr.limit.pct) + '%', fmtBytes(tr.limit.used) + ' / ' + fmtBytes(tr.limit.bytes), tr.limit.pct));\n    box.appendChild(tot);\n    var rows = (tr.keys || []).filter(function (k) { return (tr.allTime.per[k] && (tr.allTime.per[k].up + tr.allTime.per[k].down) > 0) || (tr.active[k] > 0); });\n    if (rows.length) {\n      var tb = h('table', null, h('thead', null, h('tr', null, h('th', { text: t('proto') }), h('th', { class: 'num', text: t('live') }), h('th', { class: 'num', text: t('month') }), h('th', { class: 'num', text: t('all') }))), h('tbody'));\n      rows.forEach(function (k) { var m = tr.month.per[k] || { up: 0, down: 0 }; var a = tr.allTime.per[k] || { up: 0, down: 0 }; tb.lastChild.appendChild(h('tr', null, h('td', { text: k }), h('td', { class: 'num', text: String(tr.active[k] || 0) }), h('td', { class: 'num', text: fmtBytes(m.up + m.down) }), h('td', { class: 'num', text: fmtBytes(a.up + a.down) }))); });\n      box.appendChild(h('div', { class: 'tbl-wrap' }, tb));\n    }\n    box.appendChild(h('div', { class: 'row wrap-row' }, h('button', { class: 'btn sm', type: 'button', text: t('reset'), onclick: function () { api('traffic/reset', { method: 'POST' }).then(refresh); } })));\n  }\n  function renderSec(s) {\n    var info = [];\n    info.push(s.edge ? 'TLS: platform edge' : (s.pinned ? t('pinned') : t('notPinned')));\n    if (s.logCrash && s.logCrash.length) info.push(t('crashes') + ':\\n' + s.logCrash.join('\\n'));\n    ['btnOut', 'pwForm', 'btnLogoutAll'].forEach(function (id) { $(id).hidden = !!s.authOpen; });\n    $('secInfo').textContent = info.join('\\n'); $('secInfo').style.whiteSpace = 'pre-wrap';\n    $('footInfo').textContent = s.brand + ' · ' + s.platform;\n  }\n  function renderTips() { var ul = clear($('tips')); ['tip1', 'tip2', 'tip3', 'tip4', 'tip5', 'tip6', 'tip7'].forEach(function (k) { ul.appendChild(h('li', { text: t(k) })); }); }\n  function render(s) {\n    S = s; renderTips(); renderStats(s); renderSubs(s); renderNodes(s); renderTraffic(s); renderSec(s);\n    var inp = $('prefixInput'); if (!prefixDirty && document.activeElement !== inp) inp.value = s.prefix;\n    renderPreview();\n  }\n  function refresh() { return api('status').then(function (s) { if (s && s.ok) render(s); }).catch(function () {}); }\n\n  // ---------------- events ----------------\n  $('prefixInput').addEventListener('input', function () { prefixDirty = true; renderPreview(); });\n  $('prefixInput').addEventListener('keydown', function (e) { if (e.key === 'Enter') { e.preventDefault(); $('prefixSave').click(); } });\n  $('prefixSave').addEventListener('click', function () {\n    var b = $('prefixSave'); b.disabled = true;\n    api('settings', { method: 'POST', body: { nodePrefix: sanitize($('prefixInput').value) } }).then(function (r) {\n      if (r && r.ok) { prefixDirty = false; $('prefixInput').value = r.nodePrefix; toast(t('saved')); return refresh(); } toast(t('failed'));\n    }).catch(function () { toast(t('failed')); }).then(function () { b.disabled = false; });\n  });\n  $('btnRotateToken').addEventListener('click', function () { if (confirm(t('confirmToken'))) api('rotate-token', { method: 'POST' }).then(function (r) { if (r.ok) { toast(t('saved')); refresh(); } }); });\n  $('btnRotateUuid').addEventListener('click', function () { if (confirm(t('confirmUuid'))) api('rotate-uuid', { method: 'POST', body: { confirm: true } }).then(function (r) { toast(r.ok ? t('saved') : t('failed')); refresh(); }); });\n  $('btnLogoutAll').addEventListener('click', function () { if (confirm(t('confirmLogout'))) api('logout-all', { method: 'POST' }).then(function () { location.href = BASE + '/login'; }); });\n  $('pwForm').addEventListener('submit', function (e) {\n    e.preventDefault();\n    api('password', { method: 'POST', body: { current: $('pwCur').value, next: $('pwNew').value } }).then(function (r) { if (r.ok) { $('pwCur').value = ''; $('pwNew').value = ''; toast(t('pwDone')); } else toast(t('pwBad')); });\n  });\n  $('btnLang').addEventListener('click', function () { lang = lang === 'fa' ? 'en' : 'fa'; localStorage.setItem('gate.lang', lang); applyLang(); if (S) render(S); });\n  $('btnTheme').addEventListener('click', function () { var cur = document.documentElement.getAttribute('data-theme'); var next = cur === 'dark' ? 'light' : 'dark'; document.documentElement.setAttribute('data-theme', next); localStorage.setItem('gate.theme', next); });\n  $('qrClose').addEventListener('click', function () { $('qrDlg').close(); }); $('textClose').addEventListener('click', function () { $('textDlg').close(); });\n  $('textCopy').addEventListener('click', function () { copy($('textArea').value); });\n  var th = localStorage.getItem('gate.theme'); if (th) document.documentElement.setAttribute('data-theme', th);\n\n  applyLang(); refresh();\n  setInterval(function () { if (!document.hidden) refresh(); }, 5000);\n  document.addEventListener('visibilitychange', function () { if (!document.hidden) refresh(); });\n})();\n","qr.js":"// QR Code Generator for JavaScript, (c) 2009 Kazuhiko Arase, MIT License (http://www.opensource.org/licenses/mit-license.php)\nvar qrcode=function(){var t=function(t,r){var e=t,n=g[r],o=null,i=0,a=null,u=[],f={},c=function(t,r){o=function(t){for(var r=new Array(t),e=0;e<t;e+=1){r[e]=new Array(t);for(var n=0;n<t;n+=1)r[e][n]=null}return r}(i=4*e+17),l(0,0),l(i-7,0),l(0,i-7),s(),h(),d(t,r),e>=7&&v(t),null==a&&(a=p(e,n,u)),w(a,r)},l=function(t,r){for(var e=-1;e<=7;e+=1)if(!(t+e<=-1||i<=t+e))for(var n=-1;n<=7;n+=1)r+n<=-1||i<=r+n||(o[t+e][r+n]=0<=e&&e<=6&&(0==n||6==n)||0<=n&&n<=6&&(0==e||6==e)||2<=e&&e<=4&&2<=n&&n<=4)},h=function(){for(var t=8;t<i-8;t+=1)null==o[t][6]&&(o[t][6]=t%2==0);for(var r=8;r<i-8;r+=1)null==o[6][r]&&(o[6][r]=r%2==0)},s=function(){for(var t=B.getPatternPosition(e),r=0;r<t.length;r+=1)for(var n=0;n<t.length;n+=1){var i=t[r],a=t[n];if(null==o[i][a])for(var u=-2;u<=2;u+=1)for(var f=-2;f<=2;f+=1)o[i+u][a+f]=-2==u||2==u||-2==f||2==f||0==u&&0==f}},v=function(t){for(var r=B.getBCHTypeNumber(e),n=0;n<18;n+=1){var a=!t&&1==(r>>n&1);o[Math.floor(n/3)][n%3+i-8-3]=a}for(n=0;n<18;n+=1){a=!t&&1==(r>>n&1);o[n%3+i-8-3][Math.floor(n/3)]=a}},d=function(t,r){for(var e=n<<3|r,a=B.getBCHTypeInfo(e),u=0;u<15;u+=1){var f=!t&&1==(a>>u&1);u<6?o[u][8]=f:u<8?o[u+1][8]=f:o[i-15+u][8]=f}for(u=0;u<15;u+=1){f=!t&&1==(a>>u&1);u<8?o[8][i-u-1]=f:u<9?o[8][15-u-1+1]=f:o[8][15-u-1]=f}o[i-8][8]=!t},w=function(t,r){for(var e=-1,n=i-1,a=7,u=0,f=B.getMaskFunction(r),c=i-1;c>0;c-=2)for(6==c&&(c-=1);;){for(var g=0;g<2;g+=1)if(null==o[n][c-g]){var l=!1;u<t.length&&(l=1==(t[u]>>>a&1)),f(n,c-g)&&(l=!l),o[n][c-g]=l,-1==(a-=1)&&(u+=1,a=7)}if((n+=e)<0||i<=n){n-=e,e=-e;break}}},p=function(t,r,e){for(var n=A.getRSBlocks(t,r),o=b(),i=0;i<e.length;i+=1){var a=e[i];o.put(a.getMode(),4),o.put(a.getLength(),B.getLengthInBits(a.getMode(),t)),a.write(o)}var u=0;for(i=0;i<n.length;i+=1)u+=n[i].dataCount;if(o.getLengthInBits()>8*u)throw\"code length overflow. (\"+o.getLengthInBits()+\">\"+8*u+\")\";for(o.getLengthInBits()+4<=8*u&&o.put(0,4);o.getLengthInBits()%8!=0;)o.putBit(!1);for(;!(o.getLengthInBits()>=8*u||(o.put(236,8),o.getLengthInBits()>=8*u));)o.put(17,8);return function(t,r){for(var e=0,n=0,o=0,i=new Array(r.length),a=new Array(r.length),u=0;u<r.length;u+=1){var f=r[u].dataCount,c=r[u].totalCount-f;n=Math.max(n,f),o=Math.max(o,c),i[u]=new Array(f);for(var g=0;g<i[u].length;g+=1)i[u][g]=255&t.getBuffer()[g+e];e+=f;var l=B.getErrorCorrectPolynomial(c),h=k(i[u],l.getLength()-1).mod(l);for(a[u]=new Array(l.getLength()-1),g=0;g<a[u].length;g+=1){var s=g+h.getLength()-a[u].length;a[u][g]=s>=0?h.getAt(s):0}}var v=0;for(g=0;g<r.length;g+=1)v+=r[g].totalCount;var d=new Array(v),w=0;for(g=0;g<n;g+=1)for(u=0;u<r.length;u+=1)g<i[u].length&&(d[w]=i[u][g],w+=1);for(g=0;g<o;g+=1)for(u=0;u<r.length;u+=1)g<a[u].length&&(d[w]=a[u][g],w+=1);return d}(o,n)};f.addData=function(t,r){var e=null;switch(r=r||\"Byte\"){case\"Numeric\":e=M(t);break;case\"Alphanumeric\":e=x(t);break;case\"Byte\":e=m(t);break;case\"Kanji\":e=L(t);break;default:throw\"mode:\"+r}u.push(e),a=null},f.isDark=function(t,r){if(t<0||i<=t||r<0||i<=r)throw t+\",\"+r;return o[t][r]},f.getModuleCount=function(){return i},f.make=function(){if(e<1){for(var t=1;t<40;t++){for(var r=A.getRSBlocks(t,n),o=b(),i=0;i<u.length;i++){var a=u[i];o.put(a.getMode(),4),o.put(a.getLength(),B.getLengthInBits(a.getMode(),t)),a.write(o)}var g=0;for(i=0;i<r.length;i++)g+=r[i].dataCount;if(o.getLengthInBits()<=8*g)break}e=t}c(!1,function(){for(var t=0,r=0,e=0;e<8;e+=1){c(!0,e);var n=B.getLostPoint(f);(0==e||t>n)&&(t=n,r=e)}return r}())},f.createTableTag=function(t,r){t=t||2;var e=\"\";e+='<table style=\"',e+=\" border-width: 0px; border-style: none;\",e+=\" border-collapse: collapse;\",e+=\" padding: 0px; margin: \"+(r=void 0===r?4*t:r)+\"px;\",e+='\">',e+=\"<tbody>\";for(var n=0;n<f.getModuleCount();n+=1){e+=\"<tr>\";for(var o=0;o<f.getModuleCount();o+=1)e+='<td style=\"',e+=\" border-width: 0px; border-style: none;\",e+=\" border-collapse: collapse;\",e+=\" padding: 0px; margin: 0px;\",e+=\" width: \"+t+\"px;\",e+=\" height: \"+t+\"px;\",e+=\" background-color: \",e+=f.isDark(n,o)?\"#000000\":\"#ffffff\",e+=\";\",e+='\"/>';e+=\"</tr>\"}return e+=\"</tbody>\",e+=\"</table>\"},f.createSvgTag=function(t,r,e,n){var o={};\"object\"==typeof arguments[0]&&(t=(o=arguments[0]).cellSize,r=o.margin,e=o.alt,n=o.title),t=t||2,r=void 0===r?4*t:r,(e=\"string\"==typeof e?{text:e}:e||{}).text=e.text||null,e.id=e.text?e.id||\"qrcode-description\":null,(n=\"string\"==typeof n?{text:n}:n||{}).text=n.text||null,n.id=n.text?n.id||\"qrcode-title\":null;var i,a,u,c,g=f.getModuleCount()*t+2*r,l=\"\";for(c=\"l\"+t+\",0 0,\"+t+\" -\"+t+\",0 0,-\"+t+\"z \",l+='<svg version=\"1.1\" xmlns=\"http://www.w3.org/2000/svg\"',l+=o.scalable?\"\":' width=\"'+g+'px\" height=\"'+g+'px\"',l+=' viewBox=\"0 0 '+g+\" \"+g+'\" ',l+=' preserveAspectRatio=\"xMinYMin meet\"',l+=n.text||e.text?' role=\"img\" aria-labelledby=\"'+y([n.id,e.id].join(\" \").trim())+'\"':\"\",l+=\">\",l+=n.text?'<title id=\"'+y(n.id)+'\">'+y(n.text)+\"</title>\":\"\",l+=e.text?'<description id=\"'+y(e.id)+'\">'+y(e.text)+\"</description>\":\"\",l+='<rect width=\"100%\" height=\"100%\" fill=\"white\" cx=\"0\" cy=\"0\"/>',l+='<path d=\"',a=0;a<f.getModuleCount();a+=1)for(u=a*t+r,i=0;i<f.getModuleCount();i+=1)f.isDark(a,i)&&(l+=\"M\"+(i*t+r)+\",\"+u+c);return l+='\" stroke=\"transparent\" fill=\"black\"/>',l+=\"</svg>\"},f.createDataURL=function(t,r){t=t||2,r=void 0===r?4*t:r;var e=f.getModuleCount()*t+2*r,n=r,o=e-r;return I(e,e,function(r,e){if(n<=r&&r<o&&n<=e&&e<o){var i=Math.floor((r-n)/t),a=Math.floor((e-n)/t);return f.isDark(a,i)?0:1}return 1})},f.createImgTag=function(t,r,e){t=t||2,r=void 0===r?4*t:r;var n=f.getModuleCount()*t+2*r,o=\"\";return o+=\"<img\",o+=' src=\"',o+=f.createDataURL(t,r),o+='\"',o+=' width=\"',o+=n,o+='\"',o+=' height=\"',o+=n,o+='\"',e&&(o+=' alt=\"',o+=y(e),o+='\"'),o+=\"/>\"};var y=function(t){for(var r=\"\",e=0;e<t.length;e+=1){var n=t.charAt(e);switch(n){case\"<\":r+=\"&lt;\";break;case\">\":r+=\"&gt;\";break;case\"&\":r+=\"&amp;\";break;case'\"':r+=\"&quot;\";break;default:r+=n}}return r};return f.createASCII=function(t,r){if((t=t||1)<2)return function(t){t=void 0===t?2:t;var r,e,n,o,i,a=1*f.getModuleCount()+2*t,u=t,c=a-t,g={\"██\":\"█\",\"█ \":\"▀\",\" █\":\"▄\",\"  \":\" \"},l={\"██\":\"▀\",\"█ \":\"▀\",\" █\":\" \",\"  \":\" \"},h=\"\";for(r=0;r<a;r+=2){for(n=Math.floor((r-u)/1),o=Math.floor((r+1-u)/1),e=0;e<a;e+=1)i=\"█\",u<=e&&e<c&&u<=r&&r<c&&f.isDark(n,Math.floor((e-u)/1))&&(i=\" \"),u<=e&&e<c&&u<=r+1&&r+1<c&&f.isDark(o,Math.floor((e-u)/1))?i+=\" \":i+=\"█\",h+=t<1&&r+1>=c?l[i]:g[i];h+=\"\\n\"}return a%2&&t>0?h.substring(0,h.length-a-1)+Array(a+1).join(\"▀\"):h.substring(0,h.length-1)}(r);t-=1,r=void 0===r?2*t:r;var e,n,o,i,a=f.getModuleCount()*t+2*r,u=r,c=a-r,g=Array(t+1).join(\"██\"),l=Array(t+1).join(\"  \"),h=\"\",s=\"\";for(e=0;e<a;e+=1){for(o=Math.floor((e-u)/t),s=\"\",n=0;n<a;n+=1)i=1,u<=n&&n<c&&u<=e&&e<c&&f.isDark(o,Math.floor((n-u)/t))&&(i=0),s+=i?g:l;for(o=0;o<t;o+=1)h+=s+\"\\n\"}return h.substring(0,h.length-1)},f.renderTo2dContext=function(t,r){r=r||2;for(var e=f.getModuleCount(),n=0;n<e;n++)for(var o=0;o<e;o++)t.fillStyle=f.isDark(n,o)?\"black\":\"white\",t.fillRect(n*r,o*r,r,r)},f};t.stringToBytes=(t.stringToBytesFuncs={default:function(t){for(var r=[],e=0;e<t.length;e+=1){var n=t.charCodeAt(e);r.push(255&n)}return r}}).default,t.createStringToBytes=function(t,r){var e=function(){for(var e=S(t),n=function(){var t=e.read();if(-1==t)throw\"eof\";return t},o=0,i={};;){var a=e.read();if(-1==a)break;var u=n(),f=n()<<8|n();i[String.fromCharCode(a<<8|u)]=f,o+=1}if(o!=r)throw o+\" != \"+r;return i}(),n=\"?\".charCodeAt(0);return function(t){for(var r=[],o=0;o<t.length;o+=1){var i=t.charCodeAt(o);if(i<128)r.push(i);else{var a=e[t.charAt(o)];\"number\"==typeof a?(255&a)==a?r.push(a):(r.push(a>>>8),r.push(255&a)):r.push(n)}}return r}};var r,e,n,o,i,a=1,u=2,f=4,c=8,g={L:1,M:0,Q:3,H:2},l=0,h=1,s=2,v=3,d=4,w=5,p=6,y=7,B=(r=[[],[6,18],[6,22],[6,26],[6,30],[6,34],[6,22,38],[6,24,42],[6,26,46],[6,28,50],[6,30,54],[6,32,58],[6,34,62],[6,26,46,66],[6,26,48,70],[6,26,50,74],[6,30,54,78],[6,30,56,82],[6,30,58,86],[6,34,62,90],[6,28,50,72,94],[6,26,50,74,98],[6,30,54,78,102],[6,28,54,80,106],[6,32,58,84,110],[6,30,58,86,114],[6,34,62,90,118],[6,26,50,74,98,122],[6,30,54,78,102,126],[6,26,52,78,104,130],[6,30,56,82,108,134],[6,34,60,86,112,138],[6,30,58,86,114,142],[6,34,62,90,118,146],[6,30,54,78,102,126,150],[6,24,50,76,102,128,154],[6,28,54,80,106,132,158],[6,32,58,84,110,136,162],[6,26,54,82,110,138,166],[6,30,58,86,114,142,170]],e=1335,n=7973,i=function(t){for(var r=0;0!=t;)r+=1,t>>>=1;return r},(o={}).getBCHTypeInfo=function(t){for(var r=t<<10;i(r)-i(e)>=0;)r^=e<<i(r)-i(e);return 21522^(t<<10|r)},o.getBCHTypeNumber=function(t){for(var r=t<<12;i(r)-i(n)>=0;)r^=n<<i(r)-i(n);return t<<12|r},o.getPatternPosition=function(t){return r[t-1]},o.getMaskFunction=function(t){switch(t){case l:return function(t,r){return(t+r)%2==0};case h:return function(t,r){return t%2==0};case s:return function(t,r){return r%3==0};case v:return function(t,r){return(t+r)%3==0};case d:return function(t,r){return(Math.floor(t/2)+Math.floor(r/3))%2==0};case w:return function(t,r){return t*r%2+t*r%3==0};case p:return function(t,r){return(t*r%2+t*r%3)%2==0};case y:return function(t,r){return(t*r%3+(t+r)%2)%2==0};default:throw\"bad maskPattern:\"+t}},o.getErrorCorrectPolynomial=function(t){for(var r=k([1],0),e=0;e<t;e+=1)r=r.multiply(k([1,C.gexp(e)],0));return r},o.getLengthInBits=function(t,r){if(1<=r&&r<10)switch(t){case a:return 10;case u:return 9;case f:case c:return 8;default:throw\"mode:\"+t}else if(r<27)switch(t){case a:return 12;case u:return 11;case f:return 16;case c:return 10;default:throw\"mode:\"+t}else{if(!(r<41))throw\"type:\"+r;switch(t){case a:return 14;case u:return 13;case f:return 16;case c:return 12;default:throw\"mode:\"+t}}},o.getLostPoint=function(t){for(var r=t.getModuleCount(),e=0,n=0;n<r;n+=1)for(var o=0;o<r;o+=1){for(var i=0,a=t.isDark(n,o),u=-1;u<=1;u+=1)if(!(n+u<0||r<=n+u))for(var f=-1;f<=1;f+=1)o+f<0||r<=o+f||0==u&&0==f||a==t.isDark(n+u,o+f)&&(i+=1);i>5&&(e+=3+i-5)}for(n=0;n<r-1;n+=1)for(o=0;o<r-1;o+=1){var c=0;t.isDark(n,o)&&(c+=1),t.isDark(n+1,o)&&(c+=1),t.isDark(n,o+1)&&(c+=1),t.isDark(n+1,o+1)&&(c+=1),0!=c&&4!=c||(e+=3)}for(n=0;n<r;n+=1)for(o=0;o<r-6;o+=1)t.isDark(n,o)&&!t.isDark(n,o+1)&&t.isDark(n,o+2)&&t.isDark(n,o+3)&&t.isDark(n,o+4)&&!t.isDark(n,o+5)&&t.isDark(n,o+6)&&(e+=40);for(o=0;o<r;o+=1)for(n=0;n<r-6;n+=1)t.isDark(n,o)&&!t.isDark(n+1,o)&&t.isDark(n+2,o)&&t.isDark(n+3,o)&&t.isDark(n+4,o)&&!t.isDark(n+5,o)&&t.isDark(n+6,o)&&(e+=40);var g=0;for(o=0;o<r;o+=1)for(n=0;n<r;n+=1)t.isDark(n,o)&&(g+=1);return e+=Math.abs(100*g/r/r-50)/5*10},o),C=function(){for(var t=new Array(256),r=new Array(256),e=0;e<8;e+=1)t[e]=1<<e;for(e=8;e<256;e+=1)t[e]=t[e-4]^t[e-5]^t[e-6]^t[e-8];for(e=0;e<255;e+=1)r[t[e]]=e;var n={glog:function(t){if(t<1)throw\"glog(\"+t+\")\";return r[t]},gexp:function(r){for(;r<0;)r+=255;for(;r>=256;)r-=255;return t[r]}};return n}();function k(t,r){if(void 0===t.length)throw t.length+\"/\"+r;var e=function(){for(var e=0;e<t.length&&0==t[e];)e+=1;for(var n=new Array(t.length-e+r),o=0;o<t.length-e;o+=1)n[o]=t[o+e];return n}(),n={getAt:function(t){return e[t]},getLength:function(){return e.length},multiply:function(t){for(var r=new Array(n.getLength()+t.getLength()-1),e=0;e<n.getLength();e+=1)for(var o=0;o<t.getLength();o+=1)r[e+o]^=C.gexp(C.glog(n.getAt(e))+C.glog(t.getAt(o)));return k(r,0)},mod:function(t){if(n.getLength()-t.getLength()<0)return n;for(var r=C.glog(n.getAt(0))-C.glog(t.getAt(0)),e=new Array(n.getLength()),o=0;o<n.getLength();o+=1)e[o]=n.getAt(o);for(o=0;o<t.getLength();o+=1)e[o]^=C.gexp(C.glog(t.getAt(o))+r);return k(e,0).mod(t)}};return n}var A=function(){var t=[[1,26,19],[1,26,16],[1,26,13],[1,26,9],[1,44,34],[1,44,28],[1,44,22],[1,44,16],[1,70,55],[1,70,44],[2,35,17],[2,35,13],[1,100,80],[2,50,32],[2,50,24],[4,25,9],[1,134,108],[2,67,43],[2,33,15,2,34,16],[2,33,11,2,34,12],[2,86,68],[4,43,27],[4,43,19],[4,43,15],[2,98,78],[4,49,31],[2,32,14,4,33,15],[4,39,13,1,40,14],[2,121,97],[2,60,38,2,61,39],[4,40,18,2,41,19],[4,40,14,2,41,15],[2,146,116],[3,58,36,2,59,37],[4,36,16,4,37,17],[4,36,12,4,37,13],[2,86,68,2,87,69],[4,69,43,1,70,44],[6,43,19,2,44,20],[6,43,15,2,44,16],[4,101,81],[1,80,50,4,81,51],[4,50,22,4,51,23],[3,36,12,8,37,13],[2,116,92,2,117,93],[6,58,36,2,59,37],[4,46,20,6,47,21],[7,42,14,4,43,15],[4,133,107],[8,59,37,1,60,38],[8,44,20,4,45,21],[12,33,11,4,34,12],[3,145,115,1,146,116],[4,64,40,5,65,41],[11,36,16,5,37,17],[11,36,12,5,37,13],[5,109,87,1,110,88],[5,65,41,5,66,42],[5,54,24,7,55,25],[11,36,12,7,37,13],[5,122,98,1,123,99],[7,73,45,3,74,46],[15,43,19,2,44,20],[3,45,15,13,46,16],[1,135,107,5,136,108],[10,74,46,1,75,47],[1,50,22,15,51,23],[2,42,14,17,43,15],[5,150,120,1,151,121],[9,69,43,4,70,44],[17,50,22,1,51,23],[2,42,14,19,43,15],[3,141,113,4,142,114],[3,70,44,11,71,45],[17,47,21,4,48,22],[9,39,13,16,40,14],[3,135,107,5,136,108],[3,67,41,13,68,42],[15,54,24,5,55,25],[15,43,15,10,44,16],[4,144,116,4,145,117],[17,68,42],[17,50,22,6,51,23],[19,46,16,6,47,17],[2,139,111,7,140,112],[17,74,46],[7,54,24,16,55,25],[34,37,13],[4,151,121,5,152,122],[4,75,47,14,76,48],[11,54,24,14,55,25],[16,45,15,14,46,16],[6,147,117,4,148,118],[6,73,45,14,74,46],[11,54,24,16,55,25],[30,46,16,2,47,17],[8,132,106,4,133,107],[8,75,47,13,76,48],[7,54,24,22,55,25],[22,45,15,13,46,16],[10,142,114,2,143,115],[19,74,46,4,75,47],[28,50,22,6,51,23],[33,46,16,4,47,17],[8,152,122,4,153,123],[22,73,45,3,74,46],[8,53,23,26,54,24],[12,45,15,28,46,16],[3,147,117,10,148,118],[3,73,45,23,74,46],[4,54,24,31,55,25],[11,45,15,31,46,16],[7,146,116,7,147,117],[21,73,45,7,74,46],[1,53,23,37,54,24],[19,45,15,26,46,16],[5,145,115,10,146,116],[19,75,47,10,76,48],[15,54,24,25,55,25],[23,45,15,25,46,16],[13,145,115,3,146,116],[2,74,46,29,75,47],[42,54,24,1,55,25],[23,45,15,28,46,16],[17,145,115],[10,74,46,23,75,47],[10,54,24,35,55,25],[19,45,15,35,46,16],[17,145,115,1,146,116],[14,74,46,21,75,47],[29,54,24,19,55,25],[11,45,15,46,46,16],[13,145,115,6,146,116],[14,74,46,23,75,47],[44,54,24,7,55,25],[59,46,16,1,47,17],[12,151,121,7,152,122],[12,75,47,26,76,48],[39,54,24,14,55,25],[22,45,15,41,46,16],[6,151,121,14,152,122],[6,75,47,34,76,48],[46,54,24,10,55,25],[2,45,15,64,46,16],[17,152,122,4,153,123],[29,74,46,14,75,47],[49,54,24,10,55,25],[24,45,15,46,46,16],[4,152,122,18,153,123],[13,74,46,32,75,47],[48,54,24,14,55,25],[42,45,15,32,46,16],[20,147,117,4,148,118],[40,75,47,7,76,48],[43,54,24,22,55,25],[10,45,15,67,46,16],[19,148,118,6,149,119],[18,75,47,31,76,48],[34,54,24,34,55,25],[20,45,15,61,46,16]],r=function(t,r){var e={};return e.totalCount=t,e.dataCount=r,e},e={};return e.getRSBlocks=function(e,n){var o=function(r,e){switch(e){case g.L:return t[4*(r-1)+0];case g.M:return t[4*(r-1)+1];case g.Q:return t[4*(r-1)+2];case g.H:return t[4*(r-1)+3];default:return}}(e,n);if(void 0===o)throw\"bad rs block @ typeNumber:\"+e+\"/errorCorrectionLevel:\"+n;for(var i=o.length/3,a=[],u=0;u<i;u+=1)for(var f=o[3*u+0],c=o[3*u+1],l=o[3*u+2],h=0;h<f;h+=1)a.push(r(c,l));return a},e}(),b=function(){var t=[],r=0,e={getBuffer:function(){return t},getAt:function(r){var e=Math.floor(r/8);return 1==(t[e]>>>7-r%8&1)},put:function(t,r){for(var n=0;n<r;n+=1)e.putBit(1==(t>>>r-n-1&1))},getLengthInBits:function(){return r},putBit:function(e){var n=Math.floor(r/8);t.length<=n&&t.push(0),e&&(t[n]|=128>>>r%8),r+=1}};return e},M=function(t){var r=a,e=t,n={getMode:function(){return r},getLength:function(t){return e.length},write:function(t){for(var r=e,n=0;n+2<r.length;)t.put(o(r.substring(n,n+3)),10),n+=3;n<r.length&&(r.length-n==1?t.put(o(r.substring(n,n+1)),4):r.length-n==2&&t.put(o(r.substring(n,n+2)),7))}},o=function(t){for(var r=0,e=0;e<t.length;e+=1)r=10*r+i(t.charAt(e));return r},i=function(t){if(\"0\"<=t&&t<=\"9\")return t.charCodeAt(0)-\"0\".charCodeAt(0);throw\"illegal char :\"+t};return n},x=function(t){var r=u,e=t,n={getMode:function(){return r},getLength:function(t){return e.length},write:function(t){for(var r=e,n=0;n+1<r.length;)t.put(45*o(r.charAt(n))+o(r.charAt(n+1)),11),n+=2;n<r.length&&t.put(o(r.charAt(n)),6)}},o=function(t){if(\"0\"<=t&&t<=\"9\")return t.charCodeAt(0)-\"0\".charCodeAt(0);if(\"A\"<=t&&t<=\"Z\")return t.charCodeAt(0)-\"A\".charCodeAt(0)+10;switch(t){case\" \":return 36;case\"$\":return 37;case\"%\":return 38;case\"*\":return 39;case\"+\":return 40;case\"-\":return 41;case\".\":return 42;case\"/\":return 43;case\":\":return 44;default:throw\"illegal char :\"+t}};return n},m=function(r){var e=f,n=t.stringToBytes(r),o={getMode:function(){return e},getLength:function(t){return n.length},write:function(t){for(var r=0;r<n.length;r+=1)t.put(n[r],8)}};return o},L=function(r){var e=c,n=t.stringToBytesFuncs.SJIS;if(!n)throw\"sjis not supported.\";!function(){var t=n(\"友\");if(2!=t.length||38726!=(t[0]<<8|t[1]))throw\"sjis not supported.\"}();var o=n(r),i={getMode:function(){return e},getLength:function(t){return~~(o.length/2)},write:function(t){for(var r=o,e=0;e+1<r.length;){var n=(255&r[e])<<8|255&r[e+1];if(33088<=n&&n<=40956)n-=33088;else{if(!(57408<=n&&n<=60351))throw\"illegal char at \"+(e+1)+\"/\"+n;n-=49472}n=192*(n>>>8&255)+(255&n),t.put(n,13),e+=2}if(e<r.length)throw\"illegal char at \"+(e+1)}};return i},D=function(){var t=[],r={writeByte:function(r){t.push(255&r)},writeShort:function(t){r.writeByte(t),r.writeByte(t>>>8)},writeBytes:function(t,e,n){e=e||0,n=n||t.length;for(var o=0;o<n;o+=1)r.writeByte(t[o+e])},writeString:function(t){for(var e=0;e<t.length;e+=1)r.writeByte(t.charCodeAt(e))},toByteArray:function(){return t},toString:function(){var r=\"\";r+=\"[\";for(var e=0;e<t.length;e+=1)e>0&&(r+=\",\"),r+=t[e];return r+=\"]\"}};return r},S=function(t){var r=t,e=0,n=0,o=0,i={read:function(){for(;o<8;){if(e>=r.length){if(0==o)return-1;throw\"unexpected end of file./\"+o}var t=r.charAt(e);if(e+=1,\"=\"==t)return o=0,-1;t.match(/^\\s$/)||(n=n<<6|a(t.charCodeAt(0)),o+=6)}var i=n>>>o-8&255;return o-=8,i}},a=function(t){if(65<=t&&t<=90)return t-65;if(97<=t&&t<=122)return t-97+26;if(48<=t&&t<=57)return t-48+52;if(43==t)return 62;if(47==t)return 63;throw\"c:\"+t};return i},I=function(t,r,e){for(var n=function(t,r){var e=t,n=r,o=new Array(t*r),i={setPixel:function(t,r,n){o[r*e+t]=n},write:function(t){t.writeString(\"GIF87a\"),t.writeShort(e),t.writeShort(n),t.writeByte(128),t.writeByte(0),t.writeByte(0),t.writeByte(0),t.writeByte(0),t.writeByte(0),t.writeByte(255),t.writeByte(255),t.writeByte(255),t.writeString(\",\"),t.writeShort(0),t.writeShort(0),t.writeShort(e),t.writeShort(n),t.writeByte(0);var r=a(2);t.writeByte(2);for(var o=0;r.length-o>255;)t.writeByte(255),t.writeBytes(r,o,255),o+=255;t.writeByte(r.length-o),t.writeBytes(r,o,r.length-o),t.writeByte(0),t.writeString(\";\")}},a=function(t){for(var r=1<<t,e=1+(1<<t),n=t+1,i=u(),a=0;a<r;a+=1)i.add(String.fromCharCode(a));i.add(String.fromCharCode(r)),i.add(String.fromCharCode(e));var f,c,g,l=D(),h=(f=l,c=0,g=0,{write:function(t,r){if(t>>>r!=0)throw\"length over\";for(;c+r>=8;)f.writeByte(255&(t<<c|g)),r-=8-c,t>>>=8-c,g=0,c=0;g|=t<<c,c+=r},flush:function(){c>0&&f.writeByte(g)}});h.write(r,n);var s=0,v=String.fromCharCode(o[s]);for(s+=1;s<o.length;){var d=String.fromCharCode(o[s]);s+=1,i.contains(v+d)?v+=d:(h.write(i.indexOf(v),n),i.size()<4095&&(i.size()==1<<n&&(n+=1),i.add(v+d)),v=d)}return h.write(i.indexOf(v),n),h.write(e,n),h.flush(),l.toByteArray()},u=function(){var t={},r=0,e={add:function(n){if(e.contains(n))throw\"dup key:\"+n;t[n]=r,r+=1},size:function(){return r},indexOf:function(r){return t[r]},contains:function(r){return void 0!==t[r]}};return e};return i}(t,r),o=0;o<r;o+=1)for(var i=0;i<t;i+=1)n.setPixel(i,o,e(i,o));var a=D();n.write(a);for(var u=function(){var t=0,r=0,e=0,n=\"\",o={},i=function(t){n+=String.fromCharCode(a(63&t))},a=function(t){if(t<0);else{if(t<26)return 65+t;if(t<52)return t-26+97;if(t<62)return t-52+48;if(62==t)return 43;if(63==t)return 47}throw\"n:\"+t};return o.writeByte=function(n){for(t=t<<8|255&n,r+=8,e+=1;r>=6;)i(t>>>r-6),r-=6},o.flush=function(){if(r>0&&(i(t<<6-r),t=0,r=0),e%3!=0)for(var o=3-e%3,a=0;a<o;a+=1)n+=\"=\"},o.toString=function(){return n},o}(),f=a.toByteArray(),c=0;c<f.length;c+=1)u.writeByte(f[c]);return u.flush(),\"data:image/gif;base64,\"+u};return t}();qrcode.stringToBytesFuncs[\"UTF-8\"]=function(t){return function(t){for(var r=[],e=0;e<t.length;e++){var n=t.charCodeAt(e);n<128?r.push(n):n<2048?r.push(192|n>>6,128|63&n):n<55296||n>=57344?r.push(224|n>>12,128|n>>6&63,128|63&n):(e++,n=65536+((1023&n)<<10|1023&t.charCodeAt(e)),r.push(240|n>>18,128|n>>12&63,128|n>>6&63,128|63&n))}return r}(t)},function(t){\"function\"==typeof define&&define.amd?define([],t):\"object\"==typeof exports&&(module.exports=t())}(function(){return qrcode});"};

// ====================================================================
//  Panel + API + subscription server (Express)
// ====================================================================
const escHtml = (s) => String(s).replace(/[&<>"']/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
const NOT_FOUND = '<html>\r\n<head><title>404 Not Found</title></head>\r\n<body>\r\n<center><h1>404 Not Found</h1></center>\r\n<hr><center>nginx</center>\r\n</body>\r\n</html>\r\n';
const wrap = (fn) => (req, res, next) => { Promise.resolve().then(() => fn(req, res, next)).catch(next); };

/** Pre-compressed, ETagged in-memory static assets (UI_ASSETS is generated at build time). */
const assetCache = new Map();
function assetFor(name) {
  if (assetCache.has(name)) return assetCache.get(name);
  const src = UI_ASSETS[name]; if (src === undefined) return null;
  const raw = Buffer.from(src, 'utf8'); const a = { raw, gz: zlib.gzipSync(raw, { level: 9 }), etag: '"' + crypto.createHash('sha1').update(raw).digest('hex').slice(0, 20) + '"' };
  assetCache.set(name, a); return a;
}
const MIME = { 'app.css': 'text/css; charset=utf-8', 'app.js': 'application/javascript; charset=utf-8', 'qr.js': 'application/javascript; charset=utf-8' };

/**
 * Extra CSRF layer for the JSON API. The real protections are the SameSite=Strict session cookie and the custom X-Gate-Req header
 * (a header other sites cannot add without a CORS preflight, which is never granted). This layer only rejects requests the
 * browser itself labels cross-site. It deliberately does NOT compare Origin with Host: hosting panels and reverse proxies
 * rewrite Host, and that comparison used to lock legitimate owners out ("Request rejected").
 */
function sameOrigin(req) {
  const sfs = req.headers['sec-fetch-site'];
  return !sfs || sfs === 'same-origin' || sfs === 'none';
}

function loginPage(g, req, mode, err) {
  const setup = mode === 'setup';
  const msg = { 1: ['Wrong password.', 'رمز عبور اشتباه است.'], 2: ['Too many attempts. Try again in 15 minutes.', 'تلاش‌های زیاد. ۱۵ دقیقه بعد دوباره امتحان کنید.'], 3: ['Password must be at least 10 characters and both fields must match.', 'رمز باید حداقل ۱۰ کاراکتر باشد و دو فیلد یکسان باشند.'], 4: ['Wrong setup key.', 'کلید راه‌اندازی اشتباه است.'], 5: ['Server busy, retry in a moment.', 'سرور مشغول است؛ کمی بعد تلاش کنید.'], 6: ['Request rejected.', 'درخواست رد شد.'] }[err];
  const L = (en, fa) => `<span class="en">${en}</span><span class="fa" lang="fa" dir="rtl">${fa}</span>`;
  return `<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><meta name="robots" content="noindex,nofollow"><title>${escHtml(g.cfg.brand)}</title><link rel="stylesheet" href="${g.base}/_/app.css"></head>
<body class="auth"><main class="auth-card"><div class="logo" aria-hidden="true"><svg viewBox="0 0 48 48" width="44" height="44"><path d="M24 4 7 11v12c0 11 7 18 17 21 10-3 17-10 17-21V11z" fill="none" stroke="currentColor" stroke-width="3" stroke-linejoin="round"/><path d="M17 24l5 5 9-10" fill="none" stroke="currentColor" stroke-width="3" stroke-linecap="round" stroke-linejoin="round"/></svg></div>
<h1>${escHtml(g.cfg.brand)}</h1><p class="lead">${setup ? L('Create the panel password', 'ساخت رمز عبور پنل') : L('Sign in to the control panel', 'ورود به پنل مدیریت')}</p>
${msg ? `<div class="alert" role="alert">${escHtml(msg[0])}<br><span lang="fa" dir="rtl">${escHtml(msg[1])}</span></div>` : ''}
<form method="post" action="${g.base}/login" autocomplete="off">
${setup ? `<label>${L('Setup key (printed in the server log)', 'کلید راه‌اندازی (در لاگ سرور چاپ شده)')}<input name="setupKey" type="password" required autocomplete="off"></label>` : ''}
<label>${L(setup ? 'New password (min. 10 characters)' : 'Password', setup ? 'رمز جدید (حداقل ۱۰ کاراکتر)' : 'رمز عبور')}<input name="password" type="password" required minlength="${setup ? 10 : 1}" autocomplete="${setup ? 'new-password' : 'current-password'}" autofocus></label>
${setup ? `<label>${L('Repeat password', 'تکرار رمز')}<input name="confirm" type="password" required minlength="10" autocomplete="new-password"></label>` : ''}
<button class="btn primary" type="submit">${setup ? L('Create & sign in', 'ساخت و ورود') : L('Sign in', 'ورود')}</button></form></main></body></html>`;
}

function createPanel(g) {
  const express = getExpress();
  const { cfg, sm, auth } = g; const base = g.base; const app = express();
  app.disable('x-powered-by'); app.disable('etag');

  // ---------- security headers ----------
  app.use((req, res, next) => {
    res.setHeader('X-Content-Type-Options', 'nosniff'); res.setHeader('X-Frame-Options', 'DENY'); res.setHeader('Referrer-Policy', 'no-referrer');
    res.setHeader('Cross-Origin-Opener-Policy', 'same-origin'); res.setHeader('Cross-Origin-Resource-Policy', 'same-origin'); res.setHeader('Permissions-Policy', 'camera=(), microphone=(), geolocation=()');
    res.setHeader('Content-Security-Policy', "default-src 'none'; script-src 'self'; style-src 'self'; img-src 'self' data:; connect-src 'self'; form-action 'self'; frame-ancestors 'none'; base-uri 'none'");
    if (auth.isHttps(req)) res.setHeader('Strict-Transport-Security', 'max-age=31536000');
    next();
  });
  app.get('/healthz', (req, res) => { res.setHeader('Cache-Control', 'no-store'); res.type('text/plain').send('ok'); });

  // ---------- XHTTP reverse proxy (public path -> Xray on loopback). Runs before everything else. ----------
  const xr = [{ path: g.urlPaths.xhttp, key: 'xhttp', label: 'VLESS-XHTTP' }, { path: g.legacy.xhttp, key: 'xhttp', label: 'VLESS-XHTTP', alias: g.urlPaths.xhttp }, { path: g.urlPaths.xhttpEnc, key: 'xhttpEnc', label: 'VLESS-XHTTP-Enc' }].filter((r) => r.path);
  const matchX = (u) => xr.find((r) => g.ports[r.key] && (u === r.path || u.startsWith(r.path + '/') || u.startsWith(r.path + '?')));
  app.use((req, res, next) => {
    const r = matchX(req.url); if (!r) return next();
    const done = Traffic.open(r.label); res.once('close', done);
    const headers = { ...req.headers }; delete headers['content-length']; if (!req.headers['content-length']) headers['transfer-encoding'] = 'chunked';
    const pr = http.request({ host: '127.0.0.1', port: g.ports[r.key], method: req.method, path: r.alias ? req.url.replace(r.path, r.alias) : req.url, headers, agent: false }, (up) => {
      try {
        const h = {}; for (const [k, v] of Object.entries(up.headers)) if (!/^(connection|keep-alive|transfer-encoding)$/i.test(k)) h[k] = v;
        res.writeHead(up.statusCode || 502, h);
      } catch (e) { up.destroy(); return res.destroy(); }
      up.on('data', (c) => Traffic.add(r.label, 0, c.length)); up.on('error', () => res.destroy()); up.pipe(res);
    });
    pr.on('error', () => { if (!res.headersSent) { try { res.statusCode = 502; res.end(); } catch (_) { /* ignore */ } } else res.destroy(); });
    res.once('close', () => pr.destroy());
    req.on('data', (c) => Traffic.add(r.label, c.length, 0)); req.on('error', () => pr.destroy()); req.pipe(pr);
  });

  // ---------- helpers ----------
  const adminSession = (req) => auth.hasSession(req);
  const hostFor = (req) => g.hostFor(req, adminSession(req));
  const admin = (req, res, next) => {
    if (!adminSession(req)) return res.status(401).json({ ok: false, error: 'auth' });
    if (req.method !== 'GET' && (req.headers['x-gate-req'] !== '1' || !sameOrigin(req))) return res.status(403).json({ ok: false, error: 'csrf' });
    res.setHeader('Cache-Control', 'no-store'); next();
  };
  const subAuth = (req, res, next) => {
    const ip = auth.ip(req); if (auth.blocked(ip)) return res.status(429).type('text/plain').send('Too Many Requests');
    const tok = String(req.query.token || req.query.t || '');
    if (adminSession(req) || (tok && safeEq(tok, auth.subToken))) { res.setHeader('Cache-Control', 'no-store'); return next(); }
    auth.fail(ip); res.status(404).type('html').send(NOT_FOUND);
  };
  const json = express.json({ limit: '8kb', type: () => true });

  // ---------- static assets ----------
  app.get(base + '/_/:file', (req, res) => {
    const a = assetFor(req.params.file); if (!a) return res.status(404).type('html').send(NOT_FOUND);
    const type = MIME[req.params.file]; res.setHeader('Content-Type', type); res.setHeader('ETag', a.etag); res.setHeader('Cache-Control', 'public, max-age=3600');
    if (req.headers['if-none-match'] === a.etag) return res.status(304).end();
    if (/\bgzip\b/.test(req.headers['accept-encoding'] || '')) { res.setHeader('Content-Encoding', 'gzip'); res.setHeader('Vary', 'Accept-Encoding'); return res.end(a.gz); }
    res.end(a.raw);
  });

  // ---------- login / logout / panel page ----------
  app.get(base + '/login', (req, res) => { if (adminSession(req)) return res.redirect(303, base); res.setHeader('Cache-Control', 'no-store'); res.type('html').send(loginPage(g, req, auth.hasPassword ? 'login' : 'setup', Number(req.query.e) || 0)); });
  app.post(base + '/login', express.urlencoded({ extended: false, limit: '4kb' }), wrap(async (req, res) => {
    if (auth.open) return res.redirect(303, base);
    const ip = auth.ip(req); const back = (e) => res.redirect(303, `${base}/login?e=${e}`);
    if (auth.blocked(ip)) return back(2);
    try {
      if (!auth.hasPassword) {   // first-run setup: requires the key from the server log
        const { setupKey = '', password = '', confirm = '' } = req.body || {};
        if (!auth.setupKey || !safeEq(String(setupKey).trim(), auth.setupKey)) { auth.fail(ip); return back(4); }
        if (password.length < 10 || password.length > 256 || password !== confirm) return back(3);
        await auth.guarded(() => auth.setPassword(password)); auth.ok(ip); Logger.ok('Panel password created.');
        auth.setCookie(req, res); return res.redirect(303, base);
      }
      const pw = String((req.body && req.body.password) || '');
      const good = await auth.guarded(() => auth.checkPassword(pw));
      if (!good) { auth.fail(ip); return back(auth.blocked(ip) ? 2 : 1); }
      auth.ok(ip); auth.setCookie(req, res); return res.redirect(303, base);
    } catch (e) { if (e.busy) return back(5); throw e; }
  }));
  app.get(base + '/logout', (req, res) => { auth.clearCookie(res); res.redirect(303, auth.open ? base : base + '/login'); });
  const panelHtml = () => UI_ASSETS['panel.html'].replace(/\{\{BRAND\}\}/g, escHtml(cfg.brand)).replace(/\{\{BASE\}\}/g, escHtml(base));
  app.get(base, (req, res) => { if (!adminSession(req)) return res.redirect(303, base + '/login'); res.setHeader('Cache-Control', 'no-store'); res.type('html').send(panelHtml()); });
  app.get(base + '/', (req, res) => res.redirect(301, base));

  // ---------- JSON API (session + CSRF header) ----------
  app.get(base + '/api/status', admin, (req, res) => {
    const host = hostFor(req); const lg = g.links(host); const list = lg.nodes();
    res.json({
      ok: true, brand: cfg.brand, base, platform: platformName(), edge: cfg.edge, host: lg.host, port: lg.port, uptime: Math.round(process.uptime()), node: process.version,
      authOpen: auth.open, prefix: sm.prefix, engines: g.engineStatus(), dropped: g.dropped(), resources: g.resources.snapshot(), traffic: Traffic.snapshot(),
      subToken: auth.subToken, plaintext: { allowed: lg.plainOk, edge: lg.edgeTls }, pinned: !!lg.pins.certHex, insecureLinks: lg.allowInsecure, logCrash: g.crashTail(),
      nodes: list.map((n) => ({ name: n.name, type: n.type, label: n.label, uri: n.uri, compat: n.compat, hasClash: !!n.clash, hasSb: !!n.sb, secure: n.secure, note: n.note, wg: n.wgConf || null, sb: n.uri ? null : (n.sb ? JSON.stringify(n.sb, null, 2) : null) }))
    });
  });
  app.post(base + '/api/settings', admin, json, (req, res) => {
    const v = req.body && req.body.nodePrefix; if (typeof v !== 'string') return res.status(400).json({ ok: false, error: 'nodePrefix must be a string' });
    const p = sm.setPrefix(v); Logger.ok(`Node prefix changed to "${p}"`);
    res.json({ ok: true, nodePrefix: p, names: g.links(hostFor(req)).nodes().map((n) => n.name) });
  });
  app.post(base + '/api/rotate-token', admin, (req, res) => { const t = auth.rotateSubToken(); Logger.ok('Subscription token rotated.'); res.json({ ok: true, subToken: t }); });
  app.post(base + '/api/rotate-uuid', admin, json, wrap(async (req, res) => {
    if (!req.body || req.body.confirm !== true) return res.status(400).json({ ok: false, error: 'confirm required' });
    sm.rotateUuid(); await g.reloadEngines(); Logger.ok('UUID rotated; engines reloaded.'); res.json({ ok: true });
  }));
  app.post(base + '/api/password', admin, json, wrap(async (req, res) => {
    if (auth.open) return res.status(400).json({ ok: false, error: 'login is disabled (PANEL_AUTH=off)' });
    const { current = '', next = '' } = req.body || {}; const ip = auth.ip(req);
    if (auth.blocked(ip)) return res.status(429).json({ ok: false, error: 'blocked' });
    if (typeof next !== 'string' || next.length < 10 || next.length > 256) return res.status(400).json({ ok: false, error: 'min10' });
    let good = false; try { good = await auth.guarded(() => auth.checkPassword(String(current))); } catch (e) { if (e.busy) return res.status(503).json({ ok: false, error: 'busy' }); throw e; }
    if (!good) { auth.fail(ip); return res.status(403).json({ ok: false, error: 'wrong' }); }
    auth.ok(ip); await auth.setPassword(next); auth.setCookie(req, res); res.json({ ok: true });
  }));
  app.post(base + '/api/logout-all', admin, (req, res) => { if (auth.open) return res.status(400).json({ ok: false }); auth.logoutAll(); auth.clearCookie(res); res.json({ ok: true }); });
  app.post(base + '/api/traffic/reset', admin, (req, res) => { Traffic.reset(); res.json({ ok: true }); });
  app.post(base + '/api/traffic/baseline', admin, json, (req, res) => { const gb = Number(req.body && req.body.gb); if (!Number.isFinite(gb) || gb < 0 || gb > 1e6) return res.status(400).json({ ok: false }); Traffic.setMonthUsedGB(gb); res.json({ ok: true }); });

  // ---------- subscriptions (session OR ?token=) ----------
  const subHeaders = (res, lg) => {
    res.setHeader('Profile-Title', 'base64:' + Buffer.from(lg.prefix.trim() || cfg.brand).toString('base64')); res.setHeader('Profile-Update-Interval', '6');
    const t = Traffic.totals(); if (t.limit) res.setHeader('Subscription-Userinfo', `upload=${Math.round(t.up)}; download=${Math.round(t.down)}; total=${Math.round(t.limit)}`);
  };
  const subRoute = (names, fn) => { for (const n of names) app.get(n, subAuth, wrap(async (req, res) => { const lg = g.links(hostFor(req)); subHeaders(res, lg); fn(req, res, lg); })); };
  const modeOf = (req) => (String(req.query.compat || '') === 'full' ? 'full' : 'v2ray');
  const subBase = (suffix) => [base + '/' + suffix, '/' + suffix];
  subRoute(subBase('sub'), (req, res, lg) => { const uris = LinkGenerator.usable(lg.nodes(), modeOf(req)).map((n) => n.uri).filter(Boolean); res.type('text/plain').send(Buffer.from(uris.join('\n')).toString('base64')); });
  subRoute(subBase('raw'), (req, res, lg) => { res.type('text/plain').send(LinkGenerator.usable(lg.nodes(), modeOf(req)).map((n) => n.uri).filter(Boolean).join('\n')); });
  subRoute(subBase('clash'), (req, res, lg) => { res.type('text/yaml').send(lg.clashYaml(lg.nodes())); });
  subRoute(subBase('sb'), (req, res, lg) => { res.type('application/json').send(lg.singboxJson(lg.nodes())); });
  subRoute(subBase('wg.conf'), (req, res, lg) => { const w = lg.nodes().find((n) => n.wgConf); if (!w) return res.status(404).type('text/plain').send('WireGuard is not enabled'); res.setHeader('Content-Disposition', 'attachment; filename="wg0.conf"'); res.type('text/plain').send(w.wgConf); });

  // ---------- fallthrough ----------
  app.use((req, res) => { res.status(404).type('html').send(NOT_FOUND); });
  app.use((err, req, res, next) => { // eslint-disable-line no-unused-vars
    logEvery('http-err:' + (err && err.message), 30000, () => Logger.warn('HTTP handler error: ' + (err && err.message)));
    if (res.headersSent) return res.destroy(); res.status(err && err.status === 400 ? 400 : 500).type('text/plain').send('Error');
  });
  return app;
}

// ====================================================================
//  Gateway: ONE public TCP port, protocol detected from the first bytes
// ====================================================================
/**
 * Parse a TLS ClientHello. Returns {need:true} if more bytes are required, else {sni, alpn}.
 * The handshake message is REASSEMBLED across TLS records: clients that use record fragmentation (a common anti-DPI
 * measure in Iran) split the ClientHello over several records, and reading only the first one loses the SNI.
 */
function parseClientHello(b) {
  try {
    let p = 0; let hs = Buffer.alloc(0);
    for (let guard = 0; guard < 64 && p + 5 <= b.length; guard++) {
      if (b[p] !== 0x16) { if (hs.length) break; return null; }                 // not a handshake record
      const recLen = b.readUInt16BE(p + 3); if (recLen > 16384 + 2048) return null;
      if (p + 5 + recLen > b.length) return { need: true };
      hs = Buffer.concat([hs, b.subarray(p + 5, p + 5 + recLen)]); p += 5 + recLen;
      if (hs.length >= 4 && hs.length >= 4 + hs.readUIntBE(1, 3)) break;
    }
    if (hs.length < 4) return { need: true };
    const total = 4 + hs.readUIntBE(1, 3); if (total > 65536) return null;
    if (hs.length < total) return { need: true };
    if (hs[0] !== 0x01) return null;
    let q = 4 + 2 + 32; q += 1 + hs[q];                                             // handshake header, version, random, session id
    q += 2 + hs.readUInt16BE(q); q += 1 + hs[q];                                    // cipher suites, compression
    const extEnd = q + 2 + hs.readUInt16BE(q); q += 2; let sni = ''; const alpn = [];
    while (q + 4 <= extEnd) {
      const type = hs.readUInt16BE(q); const len = hs.readUInt16BE(q + 2); q += 4;
      if (type === 0 && len > 5) { let r = q + 2; const end = q + len; while (r + 3 <= end) { const t = hs[r]; const l = hs.readUInt16BE(r + 1); if (t === 0) { sni = hs.toString('ascii', r + 3, r + 3 + l).toLowerCase(); break; } r += 3 + l; } }
      else if (type === 16 && len > 2) { let r = q + 2; const end = q + len; while (r < end) { const l = hs[r]; alpn.push(hs.toString('ascii', r + 1, r + 1 + l)); r += 1 + l; } }
      q += len;
    }
    return { sni, alpn };
  } catch (_) { return null; }
}
const HTTP_METHOD = /^(GET|POST|PUT|HEAD|OPTIONS|DELETE|PATCH) /;
const noop = () => {};
const { Duplex } = require('stream');

/** Re-plays the already-read ClientHello and then forwards the socket. (tls.Server takes over a socket's native handle, which would lose bytes we have put back with unshift().) */
class ReplaySocket extends Duplex {
  constructor(sock, prefix) {
    super({ allowHalfOpen: false }); this.raw = sock;
    this.remoteAddress = sock.remoteAddress; this.remotePort = sock.remotePort;
    // The saved ClientHello MUST be queued before the first byte forwarded from the socket: TLS 1.3 clients send a
    // ChangeCipherSpec record right behind the ClientHello, and it used to overtake it (an intermittent handshake stall).
    this.push(prefix);
    sock.on('data', (c) => { if (!this.push(c)) sock.pause(); });
    sock.on('end', () => this.push(null)); sock.on('error', (e) => this.destroy(e)); sock.on('close', () => this.destroy());
  }
  _read() { this.raw.resume(); }
  _write(chunk, enc, cb) { this.raw.write(chunk, cb); }
  _final(cb) { this.raw.end(); cb(); }
  _destroy(err, cb) { this.raw.destroy(); cb(err); }
  setNoDelay() { return this; } setKeepAlive() { return this; } setTimeout(ms, cb) { this.raw.setTimeout(ms, cb); return this; }
}

class Gateway {
  constructor(g, app) {
    this.g = g; this.cfg = g.cfg; this.app = app; this.open = 0; this.perIp = new Map(); this.server = null; this.plainHttp = null; this.tlsHttp = null; this.tlsServer = null; this.h2 = null; this.loopPort = 0;
    const P = g.urlPaths; const L = g.legacy;
    // upgradeable (WebSocket / HTTPUpgrade) routes: [path, port key, traffic label, needsTransportEncryption]
    this.routes = [];
    const R = (path, key, label, sensitive) => { if (path) this.routes.push({ path, key, label, sensitive }); };
    for (const t of [P, L]) {
      R(t.vlessWs, 'vlessWs', 'VLESS-WS', true); R(t.vmessWs, 'vmessWs', 'VMess-WS', false); R(t.trojanWs, 'trojanWs', 'Trojan-WS', true);
      R(t.vlessHu, 'vlessHu', 'VLESS-HTTPUpgrade', true); R(t.vmessHu, 'vmessHu', 'VMess-HTTPUpgrade', false); R(t.trojanHu, 'trojanHu', 'Trojan-HTTPUpgrade', true);
      R(t.ssWs, 'ssWs', 'Shadowsocks-WS', false); R(t.wsEnc, 'wsEnc', 'VLESS-WS-Enc', false);
    }
    this.grpc = [{ svc: P.grpcService, key: 'vlessGrpc', label: 'VLESS-gRPC' }, { svc: P.trojanGrpcService, key: 'trojanGrpc', label: 'Trojan-gRPC' }];
  }

  // ---- connection admission -------------------------------------------------------------------------
  admit(sock) {
    const cap = this.g.resources.connectionCap();
    if (this.open >= cap) { logEvery('cap', 30000, () => Logger.warn(`Connection cap reached (${this.open}/${cap}, memory level: ${this.g.resources.level}); refusing new connections.`)); sock.destroy(); return false; }
    const lim = this.cfg.limits.perIp; let ip = '';
    if (lim) { ip = sock.remoteAddress || ''; const n = this.perIp.get(ip) || 0; if (n >= lim) { sock.destroy(); return false; } this.perIp.set(ip, n + 1); }
    this.open++;
    sock.once('close', () => { this.open--; if (lim) { const n = (this.perIp.get(ip) || 1) - 1; if (n <= 0) this.perIp.delete(ip); else this.perIp.set(ip, n); } });
    return true;
  }

  // ---- raw TCP front door ---------------------------------------------------------------------------
  onConnection(sock) {
    sock.on('error', noop);
    if (!this.admit(sock)) return;
    sock.setNoDelay(true); sock.setKeepAlive(true, 30000);
    let buf = null;
    const timer = setTimeout(() => sock.destroy(), this.cfg.limits.firstByteMs);     // silent / slow-loris connections are dropped
    const onData = (chunk) => {
      buf = buf ? Buffer.concat([buf, chunk]) : chunk;
      if (buf[0] === 0x16) { const h = parseClientHello(buf); if (h && h.need && buf.length < 20000) return; sock.removeListener('data', onData); sock.pause(); clearTimeout(timer); return this.route(sock, buf, h && !h.need ? h : null); }
      if (buf.length < 4 && buf[0] !== 0x05) return;                               // need a few bytes to tell HTTP methods apart
      sock.removeListener('data', onData); sock.pause(); clearTimeout(timer); this.route(sock, buf, null);
    };
    sock.on('data', onData); sock.once('close', () => clearTimeout(timer)); sock.resume();
  }

  route(sock, buf, hello) {
    try {
      const { cfg, g } = this; const ports = g.ports;
      if (buf[0] === 0x05 && ports.socks) return this.toBackend(sock, ports.socks, buf, 'SOCKS5');
      if (hello || buf[0] === 0x16) {
        const sni = hello ? hello.sni : '';
        if (sni) {
          if (ports.reality && sni === cfg.reality.target.toLowerCase()) return this.toBackend(sock, ports.reality, buf, 'REALITY');
          if (ports.xhttpReality && sni === cfg.xhttpReality.target.toLowerCase()) return this.toBackend(sock, ports.xhttpReality, buf, 'XHTTP-REALITY');
          if (ports.anytls && sni === cfg.anytls.sni.toLowerCase()) return this.toBackend(sock, ports.anytls, buf, 'AnyTLS');
          if (ports.shadowTls && sni === cfg.shadowTls.sni.toLowerCase()) return this.toBackend(sock, ports.shadowTls, buf, 'ShadowTLS');
        }
        return this.toTls(sock, buf);
      }
      const head = buf.toString('latin1', 0, 16);
      if (ports.httpProxy && /^CONNECT /.test(head)) return this.toBackend(sock, ports.httpProxy, buf, 'HTTP-Proxy');
      if (head.startsWith('PRI * HTTP/2.0')) { if (ports.vlessGrpc && (cfg.edge || cfg.allowPlaintext)) return this.toBackend(sock, ports.vlessGrpc, buf, 'VLESS-gRPC'); return sock.destroy(); }
      if (HTTP_METHOD.test(head)) { sock.unshift(buf); this.plainHttp.emit('connection', sock); return sock.resume(); }
      if (ports.shadowsocks) return this.toBackend(sock, ports.shadowsocks, buf, 'Shadowsocks');
      sock.destroy();
    } catch (err) { logEvery('route-err', 30000, () => Logger.warn('route error: ' + err.message)); sock.destroy(); }
  }
  toTls(sock, buf) { this.tlsServer.emit('connection', new ReplaySocket(sock, buf)); }

  /** Splice a client socket to a loopback engine port. Everything is torn down together; idle flows are reaped. */
  toBackend(client, port, first, label) {
    const be = net.connect({ port, host: '127.0.0.1' }); be.setNoDelay(true);
    const kill = () => { client.destroy(); be.destroy(); };
    be.on('error', kill); client.on('error', kill); client.once('close', () => be.destroy()); be.once('close', () => client.destroy());
    const idle = this.cfg.limits.idleMs; if (idle) { client.setTimeout(idle, kill); be.setTimeout(idle, kill); }
    Traffic.track(label, client);
    be.once('connect', () => { be.write(first); client.pipe(be); be.pipe(client); client.resume(); });
  }

  // ---- WebSocket / HTTPUpgrade (plain, or decrypted by our TLS terminator) ------------------------------
  onUpgrade(req, sock, head, viaTls) {
    sock.on('error', noop);
    try {
      const url = req.url || '/'; const pathOnly = url.split('?')[0];
      const r = this.routes.find((x) => this.g.ports[x.key] && (pathOnly === x.path || pathOnly.startsWith(x.path + '/')));
      if (!r) { sock.end('HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\nConnection: close\r\n\r\n'); return; }
      if (r.sensitive && !viaTls && !this.cfg.edge && !this.cfg.allowPlaintext) { sock.end('HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\nConnection: close\r\n\r\n'); return; }
      // legacy path aliases are rewritten to the canonical path the engine expects
      let reqUrl = url; const canon = this.g.urlPaths; for (const [k, lp] of Object.entries(this.g.legacy)) if (lp && pathOnly.startsWith(lp) && canon[k]) reqUrl = canon[k] + url.slice(lp.length);
      const be = net.connect({ port: this.g.ports[r.key], host: '127.0.0.1' }); be.setNoDelay(true);
      const kill = () => { sock.destroy(); be.destroy(); };
      be.on('error', kill); sock.once('close', () => be.destroy()); be.once('close', () => sock.destroy());
      const idle = this.cfg.limits.idleMs; if (idle) { sock.setTimeout(idle, kill); be.setTimeout(idle, kill); }
      Traffic.track(r.label, sock);
      let hd = `${req.method} ${reqUrl} HTTP/1.1\r\n`; for (let i = 0; i < req.rawHeaders.length; i += 2) hd += `${req.rawHeaders[i]}: ${req.rawHeaders[i + 1]}\r\n`;
      be.once('connect', () => { be.write(hd + '\r\n'); if (head && head.length) be.write(head); sock.pipe(be); be.pipe(sock); });
    } catch (err) { logEvery('upg-err', 30000, () => Logger.warn('upgrade error: ' + err.message)); sock.destroy(); }
  }

  // ---- h2 inside our TLS: gRPC tunnels, everything else relayed to the panel -----------------------------
  backendSession(session, port) {
    session.__be = session.__be || {};
    let s = session.__be[port]; if (s && !s.closed && !s.destroyed) return s;
    s = http2.connect('http://127.0.0.1:' + port); s.on('error', noop); s.once('close', () => { if (session.__be && session.__be[port] === s) delete session.__be[port]; });
    session.once('close', () => { try { s.destroy(); } catch (_) { /* ignore */ } });
    return session.__be[port] = s;
  }
  onH2Stream(stream, headers) {
    stream.on('error', noop);
    try {
      const p = headers[':path'] || '/'; const r = this.grpc.find((x) => this.g.ports[x.key] && p.startsWith('/' + x.svc + '/'));
      if (!r || (headers['content-type'] || '').indexOf('application/grpc') !== 0) return this.relayH2(stream, headers);
      const be = this.backendSession(stream.session, this.g.ports[r.key]).request({ ':method': 'POST', ':path': p, 'content-type': headers['content-type'], te: 'trailers', 'user-agent': headers['user-agent'] || 'grpc-go/1.0' });
      const done = Traffic.open(r.label); stream.once('close', () => { done(); be.destroy(); });
      // Let the pipe finish the client stream gracefully (data, END_STREAM, trailers). Resetting it the moment the backend closes
      // could overtake response bytes still in flight, and clients drop unread data on RST_STREAM. Reset only as a delayed safety net.
      be.once('close', () => { const t = setTimeout(() => { try { stream.destroy(); } catch (_) { /* ignore */ } }, 3000); if (t.unref) t.unref(); stream.once('close', () => clearTimeout(t)); });
      be.on('error', () => stream.destroy());
      let trailers = {};
      be.on('response', (h) => { const o = { ':status': h[':status'] || 200 }; for (const k of ['content-type', 'grpc-encoding']) if (h[k]) o[k] = h[k]; try { stream.respond(o, { waitForTrailers: true }); } catch (_) { stream.destroy(); } });
      be.on('trailers', (t) => { trailers = t || {}; });
      stream.on('wantTrailers', () => { try { const t = {}; for (const [k, v] of Object.entries(trailers)) if (!k.startsWith(':')) t[k] = v; stream.sendTrailers(t); } catch (_) { /* closed */ } });
      be.on('data', (c) => { Traffic.add(r.label, 0, c.length); }); stream.on('data', (c) => { Traffic.add(r.label, c.length, 0); });
      stream.pipe(be); be.pipe(stream);
    } catch (err) { stream.destroy(); }
  }
  relayH2(stream, headers) {
    const h = {}; for (const [k, v] of Object.entries(headers)) if (!k.startsWith(':') && !/^(connection|keep-alive|transfer-encoding|upgrade|te)$/i.test(k)) h[k] = v;
    h.host = headers[':authority'] || h.host || 'localhost';
    const rq = http.request({ host: '127.0.0.1', port: this.loopPort, method: headers[':method'], path: headers[':path'], headers: h, agent: false }, (res) => {
      try { const o = { ':status': res.statusCode }; for (const [k, v] of Object.entries(res.headers)) if (!/^(connection|keep-alive|transfer-encoding|upgrade)$/i.test(k)) o[k] = v; stream.respond(o); res.pipe(stream); } catch (_) { stream.destroy(); }
    });
    rq.on('error', () => { try { stream.respond({ ':status': 502 }); stream.end(); } catch (_) { stream.destroy(); } });
    stream.once('close', () => rq.destroy()); stream.pipe(rq);
  }

  // ---- lifecycle --------------------------------------------------------------------------------------------
  async start(cert) {
    const { cfg, g } = this; const idle = cfg.limits.idleMs;
    const mkHttp = (viaTls) => {
      const s = http.createServer({ maxHeaderSize: 16384, keepAlive: true }, this.app);
      s.headersTimeout = 20000; s.requestTimeout = 0; s.timeout = 0; s.keepAliveTimeout = 65000; s.maxHeadersCount = 100;
      s.on('upgrade', (req, sock, head) => this.onUpgrade(req, sock, head, viaTls)); s.on('clientError', (err, sock) => { try { sock.destroy(); } catch (_) { /* ignore */ } }); s.on('error', (e) => logEvery('http-srv', 30000, () => Logger.warn('http server: ' + e.message)));
      return s;
    };
    this.plainHttp = mkHttp(false); this.tlsHttp = mkHttp(true);
    await new Promise((res) => this.plainHttp.listen(0, '127.0.0.1', res)); this.loopPort = this.plainHttp.address().port;
    if (cert) {
      const wantH2 = !!(g.ports.vlessGrpc || g.ports.trojanGrpc || g.ports.xhttpEnc);   // XHTTP clients (uTLS Chrome) always offer h2
      this.h2 = http2.createServer({ maxSessionMemory: 8, settings: { maxConcurrentStreams: 128 } });
      this.h2.on('stream', (st, hd) => this.onH2Stream(st, hd)); this.h2.on('session', (s) => { s.on('error', noop); if (idle) s.setTimeout(idle, () => s.destroy()); }); this.h2.on('error', noop);
      this.tlsServer = tls.createServer({ cert: cert.cert, key: cert.key, minVersion: 'TLSv1.2', ALPNProtocols: wantH2 ? ['h2', 'http/1.1'] : ['http/1.1'], handshakeTimeout: 10000, honorCipherOrder: true }, (ts) => {
        ts.on('error', noop);
        if (ts.alpnProtocol === 'h2') this.h2.emit('connection', ts); else this.tlsHttp.emit('connection', ts);
      });
      this.tlsServer.on('tlsClientError', noop); this.tlsServer.on('error', noop);
    }
    this.server = net.createServer({ pauseOnConnect: true }, (s) => this.onConnection(s));
    await new Promise((resolve, reject) => { this.server.once('error', reject); this.server.listen({ port: cfg.publicPort, host: '::', ipv6Only: false }, () => { this.server.removeListener('error', reject); resolve(); }); }).catch(async (e) => {
      if (e.code === 'EAFNOSUPPORT' || e.code === 'EADDRNOTAVAIL') { await new Promise((resolve, reject) => { this.server.once('error', reject); this.server.listen(cfg.publicPort, '0.0.0.0', resolve); }); } else throw e;
    });
    this.server.on('error', (e) => logEvery('mux-err', 10000, () => Logger.error('listener error: ' + e.message)));
    g.resources.openConns = () => this.open;
    return this;
  }
  async stop() { try { this.server && this.server.close(); this.plainHttp && this.plainHttp.close(); this.tlsServer && this.tlsServer.close(); } catch (_) { /* ignore */ } }
}

// ====================================================================
//  Bootstrap
// ====================================================================
async function discoverPublicIp() {
  if (E('PUBLIC_IP')) return E('PUBLIC_IP');
  for (const u of ['https://api.ipify.org', 'https://ifconfig.me/ip', 'https://icanhazip.com']) {
    try { const r = await fetch(u, { signal: AbortSignal.timeout(6000), headers: { 'user-agent': UA } }); const t = (await r.text()).trim(); if (net.isIP(t)) return t; } catch (_) { /* next */ }
  }
  return '';
}

let _fatalCount = []; // timestamps of recent unexpected errors
function installSafetyNet(paths) {
  const note = (kind, err) => {
    const msg = err && err.stack ? err.stack : String(err);
    try { fs.appendFileSync(paths.crashLog, `${new Date().toISOString()} ${kind}: ${msg.split('\n').slice(0, 6).join(' | ')}\n`, { mode: 0o600 }); } catch (_) { /* ignore */ }
    Logger.error(`${kind}: ${err && err.message ? err.message : err}`);
    const now = Date.now(); _fatalCount = _fatalCount.filter((t) => now - t < 60000); _fatalCount.push(now);
    // A burst of unexpected errors means the process state may be corrupt: exit, and let the supervisor start a clean worker.
    if (_fatalCount.length > 25) { Logger.error('Too many unexpected errors in 60s: exiting for a clean restart.'); process.exit(1); }
  };
  process.on('uncaughtException', (e) => note('uncaughtException', e));
  process.on('unhandledRejection', (e) => note('unhandledRejection', e));
  process.on('warning', (w) => { if (w && w.name !== 'ExperimentalWarning') logEvery('warn:' + w.name, 60000, () => Logger.warn(`${w.name}: ${w.message}`)); });
  process.on('SIGHUP', () => { /* closing the terminal must not kill the gateway */ });
  process.on('SIGPIPE', () => {});
}

async function startGate(userConfig = {}) {
  const cfg = buildConfig(userConfig);
  const paths = cfg.paths;
  installSafetyNet(paths);
  Logger.section(cfg.brand);
  Logger.item('Platform', `${platformName()}${cfg.edge ? ' (TLS edge in front)' : ''}`);
  Logger.item('Data dir', `${resolveDataDir.info.dir}  (${resolveDataDir.info.source})`);
  Logger.item('Node.js', `${process.version}   heap cap ${Math.round(require('v8').getHeapStatistics().heap_size_limit / MB)} MB`);
  if (parseInt(process.versions.node, 10) < 18) { Logger.error('Node.js 18 or newer is required.'); process.exit(1); }

  reapStaleEngines(paths);
  const sm = new StateManager(cfg); sm.load();
  const auth = new AuthStore(paths, cfg.trustProxyHops, !cfg.panelAuth); await auth.init();
  Traffic.init(paths.trafficFile);
  const resources = new Resources(cfg);
  Logger.item('Memory budget', `${resources.limits.memMb} MB    CPU ${resources.limits.cpus}    nofile ${resources.limits.nofile}    conn cap ${resources.connectionCap()}`);

  const { paths: urlPaths, legacy } = buildPaths(sm.state.pathSeed, cfg.legacyPathPrefix);
  const en = cfg.enable; const ports = {};

  // ---------------- engines needed? ----------------
  const needSb = ['vlessWs', 'vmessWs', 'trojanWs', 'vlessHttpUpgrade', 'vmessHttpUpgrade', 'trojanHttpUpgrade', 'vlessGrpc', 'trojanGrpc', 'reality', 'anytls', 'shadowTls', 'shadowsocks', 'socks', 'httpProxy', 'hysteria2', 'tuic', 'wireguard'].some((k) => en[k]);
  const needXray = en.vlessXhttp || en.xhttpReality || en.ssWs || en.vlessEnc;
  const bins = new BinaryManager(cfg);
  const [sbOk, xrOk] = await Promise.all([needSb ? bins.ensureSingBox() : false, needXray ? bins.ensureXray() : false]);
  if (en.argo) await bins.ensureCloudflared();

  // ---------------- ports ----------------
  const want = [];
  const addIf = (cond, key) => { if (cond) want.push(key); };
  if (sbOk) {
    addIf(en.vlessWs, 'vlessWs'); addIf(en.vmessWs, 'vmessWs'); addIf(en.trojanWs, 'trojanWs');
    addIf(en.vlessHttpUpgrade, 'vlessHu'); addIf(en.vmessHttpUpgrade, 'vmessHu'); addIf(en.trojanHttpUpgrade, 'trojanHu');
    addIf(en.vlessGrpc, 'vlessGrpc'); addIf(en.trojanGrpc, 'trojanGrpc'); addIf(en.reality, 'reality'); addIf(en.anytls, 'anytls');
    addIf(en.shadowTls, 'shadowTls'); addIf(en.shadowTls, 'shadowTlsDetour'); addIf(en.shadowsocks, 'shadowsocks'); addIf(en.socks, 'socks'); addIf(en.httpProxy, 'httpProxy');
  }
  if (xrOk && en.vlessEnc && !sm.ensureVlessEnc(paths.xrayBin)) en.vlessEnc = false;
  if (xrOk) { addIf(en.vlessXhttp, 'xhttp'); addIf(en.xhttpReality, 'xhttpReality'); addIf(en.ssWs, 'ssWs'); addIf(en.vlessEnc, 'xhttpEnc'); addIf(en.vlessEnc, 'wsEnc'); }
  const alloc = await allocatePorts(want.length); want.forEach((k, i) => { ports[k] = alloc[i]; });
  if (sbOk) { if (en.hysteria2) ports.hysteria2 = cfg.hysteria2.port; if (en.tuic) ports.tuic = cfg.tuic.port; if (en.wireguard) ports.wireguard = cfg.wireguard.port; }

  // ---------------- TLS certificate (for the in-gate TLS terminator and the QUIC protocols) ----------------
  const needCert = !cfg.edge || ports.hysteria2 || ports.tuic || ports.anytls;
  const cert = needCert ? ensureCert(paths, cfg.domain || 'gate.local') : null;

  // ---------------- engines ----------------
  const engineCount = (sbOk ? 1 : 0) + (xrOk ? 1 : 0) + (en.argo ? 1 : 0) || 1;
  const ctx = { cfg, state: sm.state, ports, urlPaths, engineCount };
  const engines = { sb: sbOk ? new SingBoxEngine(ctx) : null, xray: xrOk ? new XrayEngine(ctx) : null };
  const argo = new ArgoTunnel(cfg, cfg.publicPort);
  const startEngines = () => {
    if (engines.sb) { engines.sb.dropped = []; if (!engines.sb.start(resources)) Logger.warn('sing-box did not start: its protocols are unavailable.'); }
    if (engines.xray && !engines.xray.start(resources)) { Logger.warn('Xray did not start: XHTTP protocols are unavailable.'); delete ports.xhttp; delete ports.xhttpReality; delete ports.ssWs; delete ports.xhttpEnc; delete ports.wsEnc; }
  };
  startEngines();
  if (engines.sb && !resources.children.has('sing-box')) for (const k of ['vlessWs', 'vmessWs', 'trojanWs', 'vlessHu', 'vmessHu', 'trojanHu', 'vlessGrpc', 'trojanGrpc', 'reality', 'anytls', 'shadowTls', 'shadowTlsDetour', 'shadowsocks', 'socks', 'httpProxy', 'hysteria2', 'tuic', 'wireguard']) delete ports[k];
  resources.start();

  // ---------------- gate runtime object ----------------
  const g = {
    cfg, sm, auth, resources, ports, urlPaths, legacy, base: '/' + cfg.panelPath, publicIp: '', argoDomain: '',
    links(host) { return new LinkGenerator({ cfg, state: sm.state, ports, urlPaths, prefix: sm.prefix, argoDomain: g.argoDomain }, host); },
    hostFor(req, isAdmin) {
      if (cfg.forceHost) return cfg.forceHost; if (cfg.domain) return cfg.domain;
      const saved = sm.state.publicHost; const xfh = cfg.trustProxyHops > 0 ? String(req.headers['x-forwarded-host'] || '').split(',')[0] : '';
      const rh = normalizeHost(xfh || req.headers.host);
      const good = rh && isSafeHost(rh) && !isLocalHost(rh) && !/\.(internal|local|localhost)$/.test(rh);
      if (isAdmin && good) { if (!cfg.panelAuth && saved) return saved;   // login off: strangers must not be able to re-point the links
        if (saved && !isPlatformHost(saved) && isPlatformHost(rh)) return saved; sm.setPublicHost(rh); return rh; }
      // Subscription-token holders must never be able to change which host the links point to.
      return saved || g.publicIp || (good ? rh : '') || '127.0.0.1';
    },
    engineStatus() { const o = {}; for (const [n, p] of resources.children) o[n] = p.status(); return o; },
    dropped() { return engines.sb ? engines.sb.dropped : []; },
    crashTail() { const t = readText(paths.crashLog); return t ? t.trim().split('\n').slice(-3) : []; },
    async reloadEngines() { await Promise.all([engines.sb && engines.sb.stop(), engines.xray && engines.xray.stop()]); for (const k of ['sing-box', 'xray']) resources.children.delete(k); startEngines(); }
  };

  // ---------------- HTTP/TCP front door ----------------
  const app = createPanel(g);
  const gw = new Gateway(g, app);
  try { await gw.start(cert); } catch (err) {
    if (err.code === 'EADDRINUSE') Logger.error(`Port ${cfg.publicPort} is already in use. Stop the other process or set PORT.`); else Logger.error('Cannot start listener: ' + err.message);
    process.exit(1);
  }
  Logger.ok(`Gate listening on :${cfg.publicPort}`);

  // background: argo tunnel + public IP discovery (never block startup)
  if (en.argo) argo.start(resources).then((d) => { if (d) g.argoDomain = d; }).catch((e) => Logger.warn('Argo: ' + e.message));
  if (!cfg.domain && !cfg.forceHost) discoverPublicIp().then((ip) => { if (ip) { g.publicIp = ip; Logger.info(`Public IP: ${ip}`); } }).catch(() => {});

  // ---------------- banner ----------------
  const hostShow = cfg.forceHost || cfg.domain || sm.state.publicHost || `<server-ip>`;
  const scheme = cfg.edge ? 'https' : 'http'; const portShow = cfg.edge ? '' : `:${cfg.publicPort}`;
  Logger.section('Ready');
  Logger.item('Panel', `${scheme}://${hostShow}${portShow}${g.base}`);
  Logger.item('Node prefix', JSON.stringify(sm.prefix) + '  (editable in the panel)');
  Logger.item('UUID', maskSecret(sm.state.uuid));
  if (!cfg.panelAuth) {
    Logger.warn('PANEL_AUTH=off: THERE IS NO LOGIN. Anyone who can open the panel URL controls this server and sees every link and key.');
    if (cfg.panelPath === 'panel') Logger.warn('Set PANEL_PATH to a long random string: with the login off, the path is the only thing protecting the panel.');
  } else if (!auth.hasPassword) Logger.warn('No panel password yet: open the panel and create one with the setup key shown above.');
  if (!cfg.edge && !cfg.allowPlaintext) Logger.info('Plain (non-TLS) VLESS/Trojan links are hidden; set ALLOW_PLAINTEXT=true only if a CDN/TLS proxy sits in front.');
  const active = Object.keys(ports).filter((k) => !/Detour/.test(k));
  Logger.item('Active inbounds', active.join(', ') || '(none)');

  // ---------------- liveness + shutdown ----------------
  if (process.send) { const hb = setInterval(() => { try { process.send({ t: 'hb' }); } catch (_) { /* ignore */ } }, 5000); hb.unref && hb.unref(); }
  let closing = false;
  const shutdown = async (sig) => {
    if (closing) return; closing = true; Logger.info(`${sig} received: shutting down...`);
    setTimeout(() => process.exit(0), 8000).unref();
    try { Traffic.save(); } catch (_) { /* ignore */ }
    await Promise.allSettled([gw.stop(), engines.sb && engines.sb.stop(), engines.xray && engines.xray.stop(), argo.stop()]);
    process.exit(0);
  };
  process.on('SIGINT', () => shutdown('SIGINT')); process.on('SIGTERM', () => shutdown('SIGTERM'));
  process.on('exit', () => { try { Traffic.save(); } catch (_) { /* ignore */ } for (const p of resources.children.values()) { try { p.child && p.child.kill('SIGKILL'); } catch (_) { /* ignore */ } } });
  return { cfg, state: sm.state, ports, gateway: gw, resources, shutdown, urlPaths };
}

// ====================================================================
//  Entry point: supervisor -> worker
// ====================================================================
if (require.main === module) {
  if (!ENV.GATE_WORKER && envBool(E('SUPERVISOR'), true)) runSupervisor();
  else startGate({}).catch((err) => { console.error('[FATAL] startup failed:', err && err.stack || err); process.exit(1); });
}
module.exports = { startGate, buildConfig };
