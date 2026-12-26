#!/usr/bin/env node
// Twin check: runs the three.js page's own code next to icebreak.py and compares them number by number.
//   1. iceCrack(), polyArea() and slabFrom(), cut out of ThreeJSIceBreak/index.html by section marker (the way that
//      repo's checks/ice-check.mjs does): every cell, crack line and outline vertex, every cell's area, centroid, mass
//      and inertia, for 6 seeds at 3 tap points.
//   2. The whole page script from '/* ---------- physics' to '// visit counter', run on real three.js r170 (the page
//      repo's checks/vendor) with WebGL, the DOM, the textures and OrbitControls stubbed out and Math.random replaced
//      by the seeded rand both sides share. Then the page's own frame(now), tap(), Enter key handler, Hole size
//      slider, Water buttons and Freeze button are driven through scripted sessions (icebreak.py's SESSIONS), and
//      every frame is compared: each crack's segments, the reveal, the crack strokes and mask cuts drawn into the
//      canvases, the part of the crack canvas sent to the GPU, the hole walls' Float32 geometry, every piece's position, quaternion, velocity and spin, and the
//      water uniforms. The 300 frozen-in bubbles of the edge canvas (the page's first 1500 Math.random calls) too.
// Usage: node checks/js-twin.mjs [--control] [--native-math]
// Exit 0 match, 1 differ, 2 setup error. --control moves the page side's crack taps 1e-6 m, so it must exit 1.
import { existsSync, readFileSync } from 'node:fs';
import { execFileSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
process.on('uncaughtException', (e) => { console.error(e); process.exit(2); });   // a crash is 'cannot run' (2), not 'differs' (1)

const TOL = 1e-9;
const CONTROL = process.argv.includes('--control');
const NUDGE = CONTROL ? 1e-6 : 0;
const NATIVE = process.argv.includes('--native-math');
const repo = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const pageDir = resolve(repo, '../../ThreeJS/ThreeJSIceBreak');
const page = join(pageDir, 'index.html');
const vendor = join(pageDir, 'checks/vendor/three.module.js');

// ---------- pinned math ----------
// A piece's columns are clamped to their wet depth, so a last-bit difference can move a column across the clamp and
// the runs drift apart. V8 and CPython's libm may round sin and cos differently in the last bit, so both sides run
// fdlibm's algorithms: these JS functions here, installed into Math (three.js's Quaternion.setFromAxisAngle reads the
// same global Math), and their line-for-line twins js_sin and js_cos in icebreak.py. Math.hypot stays V8's own:
// icebreak.py's js_hypot is V8's algorithm and matches it bit for bit. --native-math skips the install.
const f64 = new Float64Array(1), u32 = new Uint32Array(f64.buffer);
const hiWord = (x) => { f64[0] = x; return u32[1] | 0; };
const fromWords = (hi, lo) => { u32[1] = hi >>> 0; u32[0] = lo >>> 0; return f64[0]; };
const S1 = -1.66666666666666324348e-01, S2 = 8.33333333332248946124e-03, S3 = -1.98412698298579493134e-04,
  S4 = 2.75573137070700676789e-06, S5 = -2.50507602534068634195e-08, S6 = 1.58969099521155010221e-10;
const C1 = 4.16666666666666019037e-02, C2 = -1.38888888888741095749e-03, C3 = 2.48015872894767294178e-05,
  C4 = -2.75573143513906633035e-07, C5 = 2.08757232129817482790e-09, C6 = -1.13596475577881948265e-11;
function kSin(x, y, iy) {
  const ix = hiWord(x) & 0x7FFFFFFF;
  if (ix < 0x3E400000 && Math.trunc(x) === 0) return x;
  const z = x * x, v = z * x, r = S2 + z * (S3 + z * (S4 + z * (S5 + z * S6)));
  if (iy === 0) return x + v * (S1 + z * r);
  return x - ((z * (0.5 * y - v * r) - y) - v * S1);
}
function kCos(x, y) {
  const ix = hiWord(x) & 0x7FFFFFFF;
  if (ix < 0x3E400000 && Math.trunc(x) === 0) return 1.0;
  const z = x * x, r = z * (C1 + z * (C2 + z * (C3 + z * (C4 + z * (C5 + z * C6)))));
  if (ix < 0x3FD33333) return 1.0 - (0.5 * z - (z * r - x * y));
  const qx = ix > 0x3FE90000 ? 0.28125 : fromWords(ix - 0x00200000, 0);
  const iz = 0.5 * z - qx, a = 1.0 - qx;
  return a - (iz - (z * r - x * y));
}
const nativeSin = Math.sin, nativeCos = Math.cos;   // saved before install
const NPIO2_HW = [0x3FF921FB, 0x400921FB, 0x4012D97C, 0x401921FB, 0x401F6A7A, 0x4022D97C, 0x4025FDBB, 0x402921FB,
  0x402C463A, 0x402F6A7A, 0x4031475C, 0x4032D97C, 0x40346B9C, 0x4035FDBB, 0x40378FDB, 0x403921FB,
  0x403AB41B, 0x403C463A, 0x403DD85A, 0x403F6A7A, 0x40407E4C, 0x4041475C, 0x4042106C, 0x4042D97C,
  0x4043A28C, 0x40446B9C, 0x404534AC, 0x4045FDBB, 0x4046C6CB, 0x40478FDB, 0x404858EB, 0x404921FB];
const INVPIO2 = 6.36619772367581382433e-01, PIO2_1 = 1.57079632673412561417e+00, PIO2_1T = 6.07710050650619224932e-11,
  PIO2_2 = 6.07710050630396597660e-11, PIO2_2T = 2.02226624879595063154e-21,
  PIO2_3 = 2.02226624871116645580e-21, PIO2_3T = 8.47842766036889956997e-32;
function remPio2(x) {
  const hx = hiWord(x), ix = hx & 0x7FFFFFFF;
  let z, y0;
  if (ix < 0x4002D97C) {
    if (hx > 0) {
      z = x - PIO2_1;
      if (ix !== 0x3FF921FB) { y0 = z - PIO2_1T; return [1, y0, (z - y0) - PIO2_1T]; }
      z -= PIO2_2; y0 = z - PIO2_2T; return [1, y0, (z - y0) - PIO2_2T];
    }
    z = x + PIO2_1;
    if (ix !== 0x3FF921FB) { y0 = z + PIO2_1T; return [-1, y0, (z - y0) + PIO2_1T]; }
    z += PIO2_2; y0 = z + PIO2_2T; return [-1, y0, (z - y0) + PIO2_2T];
  }
  if (ix > 0x413921FB) return null;   // past 2^19 pi/2: never reached by the page's angles
  let t = Math.abs(x);
  const n = Math.trunc(t * INVPIO2 + 0.5), fn = n;
  let r = t - fn * PIO2_1, w = fn * PIO2_1T;
  if (n < 32 && ix !== NPIO2_HW[n - 1]) {
    y0 = r - w;
  } else {
    const j = ix >> 20;
    y0 = r - w;
    let i = j - ((hiWord(y0) >> 20) & 0x7FF);
    if (i > 16) {
      t = r; w = fn * PIO2_2; r = t - w; w = fn * PIO2_2T - ((t - r) - w); y0 = r - w;
      i = j - ((hiWord(y0) >> 20) & 0x7FF);
      if (i > 49) { t = r; w = fn * PIO2_3; r = t - w; w = fn * PIO2_3T - ((t - r) - w); y0 = r - w; }
    }
  }
  const y1 = (r - y0) - w;
  return hx < 0 ? [-n, -y0, -y1] : [n, y0, y1];
}
function sin(x) {
  const ix = hiWord(x) & 0x7FFFFFFF;
  if (ix <= 0x3FE921FB) return kSin(x, 0.0, 0);
  if (ix >= 0x7FF00000) return x - x;
  const red = remPio2(x);
  if (red === null) return nativeSin(x);
  const [n, y0, y1] = red;
  switch (n & 3) {
    case 0: return kSin(y0, y1, 1);
    case 1: return kCos(y0, y1);
    case 2: return -kSin(y0, y1, 1);
    default: return -kCos(y0, y1);
  }
}
function cos(x) {
  const ix = hiWord(x) & 0x7FFFFFFF;
  if (ix <= 0x3FE921FB) return kCos(x, 0.0);
  if (ix >= 0x7FF00000) return x - x;
  const red = remPio2(x);
  if (red === null) return nativeCos(x);
  const [n, y0, y1] = red;
  switch (n & 3) {
    case 0: return kCos(y0, y1);
    case 1: return -kSin(y0, y1, 1);
    case 2: return -kCos(y0, y1);
    default: return kSin(y0, y1, 1);
  }
}
// ---------- end pinned math ----------

const fail = (msg) => { console.error(msg); process.exit(2); };
if (!existsSync(page)) fail(`Twin page not found: ${page}\nCheck out ThreeJSIceBreak at ../../ThreeJS/ThreeJSIceBreak, relative to this repository.`);
if (!existsSync(vendor)) fail(`three.js r170 not found at ${vendor}\nThe page repo's checks keep it in checks/vendor/.`);
const src = readFileSync(page, 'utf8');
const section = (from, to) => {
  const a = src.indexOf(from), b = src.indexOf(to);
  if (a < 0 || b <= a) fail(`the page section from '${from}' to '${to}' was not found in ${page}`);
  return src.slice(a, b);
};
for (const name of ['stepPiece', 'slabFrom', 'polyArea', 'iceCrack', 'inPoly', 'polyBox', 'segsCross', 'polysOverlap',
  'cellOverOpenWater', 'crackAt', 'drawSeg', 'uploadCracks', 'addWall', 'breakOut', 'push', 'resetLake', 'tap', 'frame']) {
  if (!new RegExp(`function ${name}\\(`).test(src)) fail(`function ${name} not found in ${page}`);
}
let THREE;
try {
  THREE = await import(pathToFileURL(vendor).href);
} catch (err) {
  fail(`three.js did not load from ${vendor}: ${err.message}`);
}
const cracksCode = section('/* ---------- physics', '/* ---------- light');
const pageCode = section('/* ---------- physics', '// visit counter');

// The seeded rand of the page's hole-check.mjs; icebreak.py's lehmer() is its port.
const lehmer = (seed) => { let s = seed % 2147483647 || 1; return () => ((s = (s * 16807) % 2147483647) / 2147483647); };

// ---------- 1. the crack generator on its own ----------
function dumpCrack() {
  const lib = new Function('THREE', `${cracksCode}; return { iceCrack, slabFrom, polyArea };`)(THREE);
  const out = [];
  for (let seed = 1; seed <= 6; seed++) {
    for (const [px, pz] of [[0, 0], [1, -2], [-2.7, 1.9]]) {
      const holeR = 0.5 + (seed % 5) * 0.25;
      const { cells, lines, outline } = lib.iceCrack(px + NUDGE, pz, holeR, lehmer(seed * 4271));
      const slabs = cells.map(lib.slabFrom);
      out.push({ case: [seed, px, pz, holeR], cells, lines, outline, areas: cells.map(lib.polyArea),
        slabs: slabs.map((s) => [s.cx, s.cz, s.area, s.mass, s.inertia]) });
    }
  }
  return out;
}

// ---------- 2. the whole page script, with WebGL, the DOM and the network stubbed ----------
// Canvas 2D contexts that record what the page draws: strokes (crack canvas), filled paths (mask), rectangles (edge).
function recorder() {
  const ctx = { path: [], strokes: [], fills: [], rects: [], images: [], fillStyle: '', strokeStyle: '', lineWidth: 1, lineCap: 'butt' };
  ctx.beginPath = () => { ctx.path = []; };
  ctx.moveTo = (x, y) => { ctx.path.push([x, y]); };
  ctx.lineTo = (x, y) => { ctx.path.push([x, y]); };
  ctx.closePath = () => {};
  ctx.stroke = () => { ctx.strokes.push([ctx.path[0][0], ctx.path[0][1], ctx.path[1][0], ctx.path[1][1], ctx.lineWidth]); };
  ctx.fill = () => { ctx.fills.push(ctx.path.map((p) => p.slice())); };
  ctx.fillRect = (x, y, w, h) => { ctx.rects.push([ctx.fillStyle, x, y, w, h]); };
  ctx.drawImage = (...a) => { ctx.images.push(a); };
  ctx.createRadialGradient = ctx.createLinearGradient = () => ({ addColorStop() {} });
  return ctx;
}
// three.js's TextureLoader makes <img> elements through the global document; they never load here.
globalThis.document = { createElementNS: () => ({ addEventListener() {}, removeEventListener() {}, style: {} }) };

function makePage(rand, still) {
  // The page's own Math.random calls get the seeded rand through a Math of its own. three.js keeps the global
  // Math.random for its object UUIDs (four calls per mesh, material, texture...), which would otherwise eat the
  // page's sequence; the global Math has the same fdlibm sin and cos installed, for Quaternion.setFromAxisAngle.
  const pageMath = Object.create(Math);
  pageMath.random = rand;
  const canvases = [];
  const element = (id) => {
    const el = {
      id, hidden: true, value: '', textContent: '', dataset: {}, handlers: {},
      addEventListener(ev, fn) { (el.handlers[ev] ||= []).push(fn); },
      setAttribute() {}, classList: { add() {}, remove() {} },
      querySelectorAll: () => waterButtons,
      getBoundingClientRect: () => ({ left: 0, top: 0, width: 800, height: 600 }),
    };
    return el;
  };
  const waterButtons = ['calm', 'breeze'].map((w) => { const b = element(`water-${w}`); b.dataset.water = w; return b; });
  const els = {};
  const document = {
    getElementById: (id) => (els[id] ||= element(id)),
    createElement: () => { const ctx = recorder(); const c = { width: 0, height: 0, getContext: () => ctx, ctx }; canvases.push(c); return c; },
  };
  const canvas = element('c');
  const window = { innerWidth: 800, innerHeight: 600, addEventListener() {} };
  // Each upload of a part of the crack canvas: the part copied to the patch canvas, and where it lands in the texture.
  const uploads = [];
  const renderer = { capabilities: { getMaxAnisotropy: () => 1 }, setSize() {}, render() {},
    state: { activeTexture() {} }, getContext: () => ({ TEXTURE0: 0 }),
    copyTextureToTexture(from, to, region, at) {
      const patch = from.image, [source, x, y, w, h, ...into] = patch.ctx.images.pop();
      if (source !== canvases[0] || to.image !== canvases[0]) fail('the page uploads something other than the crack canvas');
      if (region !== null || String(into) !== String([0, 0, patch.width, patch.height])) fail('the patch canvas does not hold exactly the uploaded part');
      uploads.push([x, y, w, h, at.x, at.y]);
    } };
  const reduceMotion = { matches: still };
  class OrbitControls { constructor() { this.target = new THREE.Vector3(); } update() {} }
  class GroundedSkybox extends THREE.Mesh { constructor() { super(); this.material = { toneMapped: true }; } }
  class Water extends THREE.Mesh {
    constructor(geo, o) { super(geo); this.material = { uniforms: { time: { value: 0 }, distortionScale: { value: o.distortionScale } } }; }
  }
  class RGBELoader { load() {} }
  const fetch = () => new Promise(() => {});      // the HDR never arrives: nothing in the logic waits for it
  const performance = { now: () => 0 };
  const requestAnimationFrame = () => {};
  const env = { Math: pageMath, THREE, OrbitControls, GroundedSkybox, RGBELoader, Water, renderer, reduceMotion, canvas, document, window,
    fetch, performance, requestAnimationFrame };
  // `pageCode` is the page's own script, read from the ThreeJSIceBreak repository next door.
  const api = new Function(...Object.keys(env), `${pageCode}
return { frame, tap, slabFrom, T, raycaster, hitPt, settings, water, growing,
  pieces: () => pieces, holes: () => holes, walls: () => walls, waterSpeed: () => waterSpeed };`)(...Object.values(env));
  // The raycast is the only part that needs a screen and a camera: tap() is handed its result instead.
  let nextHit = null, nextPlane = null;
  api.raycaster.intersectObjects = () => (nextHit ? [nextHit] : []);
  api.raycaster.ray.intersectPlane = (plane, target) => (nextPlane ? target.copy(nextPlane) : null);
  api.tapAt = (hit, planePoint) => { nextHit = hit; nextPlane = planePoint; api.tap(); nextHit = nextPlane = null; };
  return { ...api, els, canvas, waterButtons, canvases, uploads };
}

const state = (b) => [b.pos.x, b.pos.y, b.pos.z, b.quat.x, b.quat.y, b.quat.z, b.quat.w,
  b.vel.x, b.vel.y, b.vel.z, b.ang.x, b.ang.y, b.ang.z];

function runEvent(pg, ev) {
  const [, kind, a, b] = ev;
  if (kind === 'enter') pg.canvas.handlers.keydown.forEach((fn) => fn({ key: 'Enter', preventDefault() {} }));
  else if (kind === 'tap_ice') pg.tapAt(null, new THREE.Vector3(a + NUDGE, 0, b));
  else if (kind === 'tap_hole') {
    if (a < pg.holes().length) { const s = pg.slabFrom(pg.holes()[a]); pg.tapAt(null, new THREE.Vector3(s.cx, 0, s.cz)); }
  } else if (kind === 'tap_piece') {
    const p = pg.pieces()[a];
    if (p) pg.tapAt({ object: p.mesh, point: new THREE.Vector3(0, pg.T / 2, 0).applyQuaternion(p.quat).add(p.pos) }, null);
  } else if (kind === 'force') {
    const f = pg.els.force;
    f.value = a;
    f.handlers.input.forEach((fn) => fn());
  } else if (kind === 'water') pg.waterButtons.find((w) => w.dataset.water === a).handlers.click.forEach((fn) => fn());
  else if (kind === 'reset') pg.els.reset.handlers.click.forEach((fn) => fn());
  else fail(`unknown session event ${kind}`);
}

function dumpSession(runs) {
  const out = [];
  for (const run of runs) {
    const pg = makePage(lehmer(run.seed), run.still);
    const [crackCtx, maskCtx, edgeCtx] = pg.canvases.map((c) => c.ctx);
    const bubbles = edgeCtx.rects.filter((r) => String(r[0]).startsWith('rgba(220,240,245,'))
      .map(([style, x, y, w, h]) => [Number(style.slice(18, -1)), x, y, w, h]);
    const snow = edgeCtx.rects.find((r) => r[0] === '#eef3f6');
    out.push({ session: run, snowRows: snow ? snow[4] : null, bubbles });
    const seen = new WeakSet();
    for (let f = 1; f <= run.frames; f++) {
      for (const ev of run.events) if (ev[0] === f) runEvent(pg, ev);
      const fresh = pg.growing.filter((g) => !seen.has(g));
      fresh.forEach((g) => seen.add(g));
      const wallsBefore = pg.walls().length;
      crackCtx.strokes = []; maskCtx.fills = []; pg.uploads.length = 0;
      pg.frame(f * run.step);
      const u = pg.water.material.uniforms;
      out.push({
        f,
        cracks: fresh.map((g) => [g.x, g.z, g.holeR, g.cells, g.outline, g.segs.map((s) => [s.a[0], s.a[1], s.b[0], s.b[1], s.d])]),
        growing: pg.growing.map((g) => [g.drawn, g.broken ? 1 : 0, g.t]),
        holes: pg.holes().length, walls: pg.walls().length,
        // Float32BufferAttribute: the geometry holds float32, compared with Python's doubles rounded the same way.
        newWalls: pg.walls().slice(wallsBefore).map((m) => [Array.from(m.geometry.attributes.position.array), Array.from(m.geometry.attributes.uv.array)]),
        strokes: crackCtx.strokes, masks: maskCtx.fills, uploads: pg.uploads.slice(),
        pieces: pg.pieces().map(state),
        water: [u.time.value, pg.waterSpeed(), u.distortionScale.value, pg.settings.force],
      });
    }
  }
  return out;
}

function python(args) {
  let text;
  try {
    text = execFileSync('python3', ['-B', join(repo, 'icebreak.py'), ...args], { encoding: 'utf8', maxBuffer: 1 << 30 });
  } catch (err) {
    fail(`icebreak.py ${args.join(' ')} failed: ${err.message}`);
  }
  return text.trim().split('\n').map((line) => JSON.parse(line));
}

function compare(name, js, py) {
  const s = { values: 0, bad: 0, maxAbs: 0, maxRel: 0, worst: '', first: '' };
  const walk = (x, y, path, f32) => {
    if (path.endsWith('.newWalls')) f32 = true;
    if (typeof x === 'number' && typeof y === 'number') {
      s.values++;
      if (f32) y = Math.fround(y);
      const d = Math.abs(x - y);
      const rel = d === 0 ? 0 : d / Math.max(Math.abs(x), Math.abs(y));
      if (d > s.maxAbs) { s.maxAbs = d; s.worst = path; }
      if (rel > s.maxRel) s.maxRel = rel;
      // NaN on one side only must count: NaN > TOL is false, so test for 'not within' instead.
      const within = (Number.isNaN(x) && Number.isNaN(y)) || d <= TOL || rel <= TOL;
      if (!within && !s.bad++) s.first = `${path}: js ${x} python ${y}`;
    } else if (Array.isArray(x) && Array.isArray(y) && x.length === y.length) {
      x.forEach((v, i) => walk(v, y[i], `${path}[${i}]`, f32));
    } else if (x && y && typeof x === 'object' && typeof y === 'object' && !Array.isArray(x) && !Array.isArray(y)) {
      const keys = new Set([...Object.keys(x), ...Object.keys(y)]);
      for (const k of keys) walk(x[k], y[k], `${path}.${k}`, f32);
    } else {
      s.values++;
      const what = Array.isArray(x) && Array.isArray(y) ? `length js ${x.length} python ${y.length}` : `js ${JSON.stringify(x)} python ${JSON.stringify(y)}`;
      if (x !== y && !s.bad++) s.first = `${path}: ${what}`;
    }
  };
  if (js.length !== py.length) {
    s.bad++;
    s.first = `line count: js ${js.length} python ${py.length}`;
  } else {
    js.forEach((row, i) => walk(row, py[i], `line ${i + 1}`, false));
  }
  console.log(`${s.bad ? 'FAIL' : 'PASS'}  ${name}: ${js.length} lines, ${s.values} values, ${s.bad} beyond ${TOL}, ` +
    `max abs diff ${s.maxAbs.toExponential(3)}${s.worst ? ` (${s.worst})` : ''}, max rel diff ${s.maxRel.toExponential(3)}`);
  if (s.bad) console.log(`      first difference: ${s.first}`);
  return s.bad === 0;
}

console.log(`page: ${page}`);
if (NATIVE) {
  console.log('native-math run: V8\'s own Math.sin/cos');
} else {
  Object.assign(Math, { sin, cos });
  console.log('math: fdlibm sin and cos installed into Math on the page side, the same as icebreak.py\'s js_sin and js_cos');
}
console.log(`three.js: ${THREE.REVISION === '170' ? 'r170' : `r${THREE.REVISION} (the page uses r170)`} from ${vendor}`);
if (CONTROL) console.log('control run: the page side\'s crack taps are 1e-6 m further right, the comparison must fail');
const ok1 = compare('--dump-crack', dumpCrack(), python(['--dump-crack']));
const pySession = python(['--dump-session']);
const runs = pySession.filter((l) => l.session).map((l) => l.session);
if (!runs.length) fail('icebreak.py --dump-session printed no sessions');
const ok2 = compare('--dump-session', dumpSession(runs), pySession);
const frames = runs.reduce((n, r) => n + r.frames, 0);
console.log(`${ok1 && ok2 ? 'match' : 'differs'}: ${runs.length} sessions, ${frames} frames of the page's frame(), ${ok1 && ok2 ? 'every value' : 'not every value'} within ${TOL}`);
process.exit(ok1 && ok2 ? 0 : 1);
