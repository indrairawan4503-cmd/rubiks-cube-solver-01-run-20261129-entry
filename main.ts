// Rubik's Cube solver — variant C: hybrid IDA* + pattern databases, two-phase fallback.
// Written from scratch. Cube model follows Kociemba's cubie convention as documented
// in the kit (corners URF UFL ULB UBR DFR DLF DBL DRB, edges UR UF UL UB DR DF DL DB
// FR FL BL BR; 18 moves in the half-turn metric). All search tables are built at
// startup by breadth-first search over coordinates; nothing is read from disk
// except the input cubes. Search budgets are node counts only, never wall time,
// so two runs are byte-identical.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
const MOVE_NAMES = [];
for (let f = 0; f < 6; f++) for (let p = 0; p < 3; p++) MOVE_NAMES.push(FACES[f] + ['', '2', "'"][p]);
// Opposite face of each face (U<->D, R<->L, F<->B).
const OPP = [3, 4, 5, 0, 1, 2];

// ---- Cubie move tables for the six quarter turns (Kociemba / cubejs convention).
// For a move m: newCp[to] = oldCp[m.cp[to]], newCo[to] = (oldCo[m.cp[to]] + m.co[to]) % 3,
// newEp[to] = oldEp[m.ep[to]], newEo[to] = oldEo[m.ep[to]] ^ m.eo[to].
const BASIC_CP = [
  [3, 0, 1, 2, 4, 5, 6, 7],
  [4, 1, 2, 0, 7, 5, 6, 3],
  [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 2, 6, 3, 4, 1, 5, 7],
  [0, 1, 3, 7, 4, 5, 2, 6],
];
const BASIC_CO = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const BASIC_EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11],
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11],
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const BASIC_EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// Compose cubie moves: apply a then b. Returns {cp, co, ep, eo}.
function composeMove(a, b) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let to = 0; to < 8; to++) { cp[to] = a.cp[b.cp[to]]; co[to] = (a.co[b.cp[to]] + b.co[to]) % 3; }
  for (let to = 0; to < 12; to++) { ep[to] = a.ep[b.ep[to]]; eo[to] = a.eo[b.ep[to]] ^ b.eo[to]; }
  return { cp, co, ep, eo };
}

// The 18 moves (face*3+power): tables for cubie arrays.
const M18 = [];
for (let f = 0; f < 6; f++) {
  const base = { cp: BASIC_CP[f], co: BASIC_CO[f], ep: BASIC_EP[f], eo: BASIC_EO[f] };
  let cur = base;
  for (let p = 0; p < 3; p++) { M18.push(cur); cur = composeMove(cur, base); }
}
// SLOTMOVE[m][s] = slot the edge currently at slot s moves to under move m.
const SLOTMOVE = [];
for (let m = 0; m < 18; m++) {
  const inv = new Array(12);
  for (let to = 0; to < 12; to++) inv[M18[m].ep[to]] = to;
  SLOTMOVE.push(inv);
}

// ---- Combinatorics ----
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320, 362880, 3628800, 39916800, 479001600];
const C = [];
for (let n = 0; n <= 12; n++) { C.push(new Array(13).fill(0)); for (let k = 0; k <= n; k++) C[n][k] = FACT[n] / (FACT[k] * FACT[n - k]); }
function permIndex(arr) { // factorial number system over arr (a permutation of 0..n-1)
  let idx = 0;
  for (let i = 0; i < arr.length; i++) { let smaller = 0; for (let j = i + 1; j < arr.length; j++) if (arr[j] < arr[i]) smaller++; idx += smaller * FACT[arr.length - 1 - i]; }
  return idx;
}
function permFromIndex(idx, n, out) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  for (let i = 0; i < n; i++) { const f = FACT[n - 1 - i]; const q = (idx / f) | 0; idx -= q * f; out[i] = avail[q]; avail.splice(q, 1); }
  return out;
}
// P(n,k) = n!/(n-k)!
function permCount(n, k) { let r = 1; for (let i = 0; i < k; i++) r *= (n - i); return r; }

// ---- Coordinates ----
// twist: corner orientation, 0..2186 (base 3 of co[0..6]); flip: edge orientation,
// 0..2047 (base 2 of eo[0..10]); slice: which 4 slots hold FR,FL,BL,BR, 0..494
// (colex rank); cp: corner permutation, 0..40319.
function twistOf(co) { let idx = 0; for (let i = 0; i < 7; i++) idx = idx * 3 + co[i]; return idx; }
function coFromTwist(idx, co) {
  let sum = 0;
  for (let i = 6; i >= 0; i--) { co[i] = idx % 3; sum += co[i]; idx = (idx / 3) | 0; }
  co[7] = (3 - (sum % 3)) % 3;
  return co;
}
function flipOf(eo) { let idx = 0; for (let i = 0; i < 11; i++) idx = idx * 2 + eo[i]; return idx; }
function eoFromFlip(idx, eo) {
  let sum = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = idx % 2; sum += eo[i]; idx = (idx / 2) | 0; }
  eo[11] = sum % 2;
  return eo;
}
// positions (sorted) of the 4 slice edges -> colex rank
function sliceOfPos(p0, p1, p2, p3) { return C[p0][1] + C[p1][2] + C[p2][3] + C[p3][4]; }
function slicePositions(idx, out) {
  // invert colex rank: largest p3 with C(p3,4) <= idx, etc.
  let rem = idx;
  for (let k = 4; k >= 1; k--) { let p = k - 1; while (C[p + 1][k] <= rem) p++; out[k - 1] = p; rem -= C[p][k]; }
  return out;
}
const SLICE_SOLVED = sliceOfPos(8, 9, 10, 11); // 494

// ---- Coordinate move tables (built once at startup) ----
function buildCoordMoveTables() {
  const twMove = new Uint16Array(2187 * 18);
  const flMove = new Uint16Array(2048 * 18);
  const slMove = new Uint16Array(495 * 18);
  const cpMove = new Uint16Array(40320 * 18);
  const co = new Array(8), co2 = new Array(8);
  for (let t = 0; t < 2187; t++) {
    coFromTwist(t, co);
    for (let m = 0; m < 18; m++) {
      const mv = M18[m];
      for (let to = 0; to < 8; to++) co2[to] = (co[mv.cp[to]] + mv.co[to]) % 3;
      twMove[t * 18 + m] = twistOf(co2);
    }
  }
  const eo = new Array(12), eo2 = new Array(12);
  for (let f = 0; f < 2048; f++) {
    eoFromFlip(f, eo);
    for (let m = 0; m < 18; m++) {
      const mv = M18[m];
      for (let to = 0; to < 12; to++) eo2[to] = eo[mv.ep[to]] ^ mv.eo[to];
      flMove[f * 18 + m] = flipOf(eo2);
    }
  }
  const pos = new Array(4), pos2 = new Array(4);
  for (let s = 0; s < 495; s++) {
    slicePositions(s, pos);
    for (let m = 0; m < 18; m++) {
      for (let j = 0; j < 4; j++) pos2[j] = SLOTMOVE[m][pos[j]];
      pos2.sort((a, b) => a - b);
      slMove[s * 18 + m] = sliceOfPos(pos2[0], pos2[1], pos2[2], pos2[3]);
    }
  }
  const cp = new Array(8), cp2 = new Array(8);
  for (let c = 0; c < 40320; c++) {
    permFromIndex(c, 8, cp);
    for (let m = 0; m < 18; m++) {
      const mv = M18[m];
      for (let to = 0; to < 8; to++) cp2[to] = cp[mv.cp[to]];
      cpMove[c * 18 + m] = permIndex(cp2);
    }
  }
  return { twMove, flMove, slMove, cpMove };
}

// ---- Pattern databases (BFS distances, built once at startup) ----
function bfsPDB(n, moveTable, solved) {
  const dist = new Int8Array(n).fill(-1);
  const q = new Int32Array(n);
  let head = 0, tail = 0;
  dist[solved] = 0; q[tail++] = solved;
  while (head < tail) {
    const s = q[head++];
    const d = dist[s] + 1;
    const base = s * 18;
    for (let m = 0; m < 18; m++) {
      const ns = moveTable[base + m];
      if (dist[ns] < 0) { dist[ns] = d; q[tail++] = ns; }
    }
  }
  return dist;
}
function bfsCombined(n1, n2, move1, move2, solved1, solved2) {
  const n = n1 * n2;
  const dist = new Int8Array(n).fill(-1);
  const q = new Int32Array(n);
  let head = 0, tail = 0;
  const start = solved1 * n2 + solved2;
  dist[start] = 0; q[tail++] = start;
  while (head < tail) {
    const s = q[head++];
    const a = (s / n2) | 0, b = s % n2;
    const d = dist[s] + 1;
    const baseA = a * 18, baseB = b * 18;
    for (let m = 0; m < 18; m++) {
      const ns = move1[baseA + m] * n2 + move2[baseB + m];
      if (dist[ns] < 0) { dist[ns] = d; q[tail++] = ns; }
    }
  }
  return dist;
}
// Edge-subset PDB: distances for the positions of k tracked edges (base-12 code key).
function bfsEdgeSubset(edges) {
  const k = edges.length;
  const nc = Math.pow(12, k);
  const dist = new Int8Array(nc).fill(-1);
  const total = permCount(12, k);
  const q = new Int32Array(total);
  let head = 0, tail = 0;
  let solved = 0;
  for (let j = k - 1; j >= 0; j--) solved = solved * 12 + edges[j];
  dist[solved] = 0; q[tail++] = solved;
  const pos = new Array(k), pos2 = new Array(k);
  while (head < tail) {
    const code = q[head++];
    const d = dist[code] + 1;
    let tmp = code;
    for (let j = 0; j < k; j++) { pos[j] = tmp % 12; tmp = (tmp / 12) | 0; }
    for (let m = 0; m < 18; m++) {
      let code2 = 0;
      for (let j = k - 1; j >= 0; j--) code2 = code2 * 12 + SLOTMOVE[m][pos[j]];
      if (dist[code2] < 0) { dist[code2] = d; q[tail++] = code2; }
    }
  }
  return dist;
}

// ---- Phase-2 (Kociemba) move set and tables ----
// Phase-2 moves: U U2 U' D D2 D' R2 L2 F2 B2 (indices into the 18 moves).
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const P2_N = 10;
function buildPhase2Tables(cpMove) {
  // cp under phase-2 moves (restriction of the 18-move table).
  const cp10 = new Uint16Array(40320 * P2_N);
  for (let c = 0; c < 40320; c++) for (let i = 0; i < P2_N; i++) cp10[c * P2_N + i] = cpMove[c * 18 + P2_MOVES[i]];
  // ud: permutation of the 8 non-slice edges among slots 0..7; sp: order of the 4
  // slice edges among slice slots 8..11. Only meaningful while slice is solved.
  const ud10 = new Uint16Array(40320 * P2_N);
  const sp10 = new Uint8Array(24 * P2_N);
  const arr = new Array(8), arr2 = new Array(8);
  const sarr = new Array(4), sarr2 = new Array(4);
  for (let u = 0; u < 40320; u++) {
    permFromIndex(u, 8, arr);
    for (let i = 0; i < P2_N; i++) {
      const mv = M18[P2_MOVES[i]];
      for (let to = 0; to < 8; to++) arr2[to] = arr[mv.ep[to]];
      ud10[u * P2_N + i] = permIndex(arr2);
    }
  }
  for (let s = 0; s < 24; s++) {
    permFromIndex(s, 4, sarr);
    for (let i = 0; i < P2_N; i++) {
      const mv = M18[P2_MOVES[i]];
      for (let to = 0; to < 4; to++) sarr2[to] = sarr[mv.ep[8 + to] - 8];
      sp10[s * P2_N + i] = permIndex(sarr2);
    }
  }
  return { cp10, ud10, sp10 };
}
function bfsPDBMoves(n, moveTable, nMoves, solved) {
  const dist = new Int8Array(n).fill(-1);
  const q = new Int32Array(n);
  let head = 0, tail = 0;
  dist[solved] = 0; q[tail++] = solved;
  while (head < tail) {
    const s = q[head++];
    const d = dist[s] + 1;
    const base = s * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const ns = moveTable[base + m];
      if (dist[ns] < 0) { dist[ns] = d; q[tail++] = ns; }
    }
  }
  return dist;
}
function bfsCombinedMoves(n1, n2, move1, move2, nMoves, solved1, solved2) {
  const n = n1 * n2;
  const dist = new Int8Array(n).fill(-1);
  const q = new Int32Array(n);
  let head = 0, tail = 0;
  const start = solved1 * n2 + solved2;
  dist[start] = 0; q[tail++] = start;
  while (head < tail) {
    const s = q[head++];
    const a = (s / n2) | 0, b = s % n2;
    const d = dist[s] + 1;
    const baseA = a * nMoves, baseB = b * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const ns = move1[baseA + m] * n2 + move2[baseB + m];
      if (dist[ns] < 0) { dist[ns] = d; q[tail++] = ns; }
    }
  }
  return dist;
}

// ---- Facelet parsing (Kociemba order U,R,F,D,L,B) ----
const CORNER_FACELET = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EDGE_FACELET = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// Parse a 54-letter facelet string into cubie arrays. Returns null when invalid.
function parseCube(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  const seenC = new Set(), seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    cp[i] = j; co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    ep[i] = j; eo[i] = o;
  }
  return { cp, co, ep, eo };
}
function applyMoveCubie(st, m) {
  const mv = M18[m];
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let to = 0; to < 8; to++) { cp[to] = st.cp[mv.cp[to]]; co[to] = (st.co[mv.cp[to]] + mv.co[to]) % 3; }
  for (let to = 0; to < 12; to++) { ep[to] = st.ep[mv.ep[to]]; eo[to] = st.eo[mv.ep[to]] ^ mv.eo[to]; }
  return { cp, co, ep, eo };
}
function applyMovesCubie(st, moves) {
  let cur = st;
  for (const m of moves) cur = applyMoveCubie(cur, m);
  return cur;
}
function isSolvedCubie(st) {
  for (let i = 0; i < 8; i++) if (st.cp[i] !== i || st.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (st.ep[i] !== i || st.eo[i] !== 0) return false;
  return true;
}
// Coordinates of a cubie state: twist, flip, slice, corner perm, edge positions.
function coordsOf(st) {
  const tw = twistOf(st.co);
  const fl = flipOf(st.eo);
  const pos = [];
  for (let slot = 0; slot < 12; slot++) if (st.ep[slot] >= 8) pos.push(slot);
  const sl = sliceOfPos(pos[0], pos[1], pos[2], pos[3]);
  const cp = permIndex(st.cp);
  const posOf = new Array(12);
  for (let slot = 0; slot < 12; slot++) posOf[st.ep[slot]] = slot;
  const pA = [], pB = [];
  for (let e = 0; e < 6; e++) pA.push(posOf[e]);
  for (let e = 6; e < 12; e++) pB.push(posOf[e]);
  return { tw, fl, sl, cp, pA, pB };
}
// Phase-2 coordinates of a G1 cubie state (slice solved): corner perm, UD-edge
// perm (slots 0..7), slice-edge order (slots 8..11).
function phase2CoordsOf(st) {
  const cp = permIndex(st.cp);
  const ud = permIndex(st.ep.slice(0, 8));
  const sp = permIndex(st.ep.slice(8, 12).map((e) => e - 8));
  return { cp, ud, sp };
}

// ---- Global tables (built once) ----
let T = null;
function buildAll() {
  const coord = buildCoordMoveTables();
  const p2 = buildPhase2Tables(coord.cpMove);
  const twPDB = bfsPDB(2187, coord.twMove, 0);
  const flPDB = bfsPDB(2048, coord.flMove, 0);
  const slPDB = bfsPDB(495, coord.slMove, SLICE_SOLVED);
  const cpPDB = bfsPDB(40320, coord.cpMove, 0);
  const tfPDB = bfsCombined(2187, 2048, coord.twMove, coord.flMove, 0, 0);
  const tsPDB = bfsCombined(2187, 495, coord.twMove, coord.slMove, 0, SLICE_SOLVED);
  const fsPDB = bfsCombined(2048, 495, coord.flMove, coord.slMove, 0, SLICE_SOLVED);
  const e5a = bfsEdgeSubset([0, 1, 2, 3, 4]);
  const e5b = bfsEdgeSubset([5, 6, 7, 8, 9]);
  const e5c = bfsEdgeSubset([10, 11, 0, 1, 2]);
  const cp10PDB = bfsPDBMoves(40320, p2.cp10, P2_N, 0);
  const ud10PDB = bfsPDBMoves(40320, p2.ud10, P2_N, 0);
  const sp10PDB = bfsPDBMoves(24, p2.sp10, P2_N, 0);
  const cpSp10PDB = bfsCombinedMoves(40320, 24, p2.cp10, p2.sp10, P2_N, 0, 0);
  const udSp10PDB = bfsCombinedMoves(40320, 24, p2.ud10, p2.sp10, P2_N, 0, 0);
  T = { ...coord, ...p2, twPDB, flPDB, slPDB, cpPDB, tfPDB, tsPDB, fsPDB, e5a, e5b, e5c, cp10PDB, ud10PDB, sp10PDB, cpSp10PDB, udSp10PDB };
  return T;
}

// ---- IDA* over the full cube (18 moves) ----
// Search state (module level for speed): twist, flip, slice, corner perm,
// positions of edges 0..5 (pA) and 6..11 (pB).
let S_tw = 0, S_fl = 0, S_sl = 0, S_cp = 0;
let S_pA = [0, 1, 2, 3, 4, 5], S_pB = [6, 7, 8, 9, 10, 11];
let idaPath = new Array(24);
let idaFoundDepth = -1;
let idaNodes = 0, idaLimit = 0, idaAborted = false, idaMinNext = 0;
let totalNodes = 0;

function hMain() {
  let h = T.twPDB[S_tw];
  let v = T.flPDB[S_fl]; if (v > h) h = v;
  v = T.slPDB[S_sl]; if (v > h) h = v;
  v = T.cpPDB[S_cp]; if (v > h) h = v;
  v = T.tfPDB[S_tw * 2048 + S_fl]; if (v > h) h = v;
  v = T.tsPDB[S_tw * 495 + S_sl]; if (v > h) h = v;
  v = T.fsPDB[S_fl * 495 + S_sl]; if (v > h) h = v;
  let code = S_pA[0] + 12 * S_pA[1] + 144 * S_pA[2] + 1728 * S_pA[3] + 20736 * S_pA[4];
  v = T.e5a[code]; if (v > h) h = v;
  code = S_pA[5] + 12 * S_pB[0] + 144 * S_pB[1] + 1728 * S_pB[2] + 20736 * S_pB[3];
  v = T.e5b[code]; if (v > h) h = v;
  code = S_pB[4] + 12 * S_pB[5] + 144 * S_pA[0] + 1728 * S_pA[1] + 20736 * S_pA[2];
  v = T.e5c[code]; if (v > h) h = v;
  return h;
}
function dfsMain(g, bound, lastFace) {
  const h = hMain();
  const f = g + h;
  if (f > bound) { if (f < idaMinNext) idaMinNext = f; return false; }
  if (h === 0) { idaFoundDepth = g; return true; }
  if (++idaNodes > idaLimit) { idaAborted = true; return false; }
  const twMove = T.twMove, flMove = T.flMove, slMove = T.slMove, cpMove = T.cpMove;
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    if (OPP[face] === lastFace && face < lastFace) continue;
    const otw = S_tw, ofl = S_fl, osl = S_sl, ocp = S_cp;
    const a0 = S_pA[0], a1 = S_pA[1], a2 = S_pA[2], a3 = S_pA[3], a4 = S_pA[4], a5 = S_pA[5];
    const b0 = S_pB[0], b1 = S_pB[1], b2 = S_pB[2], b3 = S_pB[3], b4 = S_pB[4], b5 = S_pB[5];
    const sm = SLOTMOVE[m];
    S_tw = twMove[otw * 18 + m]; S_fl = flMove[ofl * 18 + m]; S_sl = slMove[osl * 18 + m]; S_cp = cpMove[ocp * 18 + m];
    S_pA[0] = sm[a0]; S_pA[1] = sm[a1]; S_pA[2] = sm[a2]; S_pA[3] = sm[a3]; S_pA[4] = sm[a4]; S_pA[5] = sm[a5];
    S_pB[0] = sm[b0]; S_pB[1] = sm[b1]; S_pB[2] = sm[b2]; S_pB[3] = sm[b3]; S_pB[4] = sm[b4]; S_pB[5] = sm[b5];
    idaPath[g] = m;
    if (dfsMain(g + 1, bound, face)) return true;
    S_tw = otw; S_fl = ofl; S_sl = osl; S_cp = ocp;
    S_pA[0] = a0; S_pA[1] = a1; S_pA[2] = a2; S_pA[3] = a3; S_pA[4] = a4; S_pA[5] = a5;
    S_pB[0] = b0; S_pB[1] = b1; S_pB[2] = b2; S_pB[3] = b3; S_pB[4] = b4; S_pB[5] = b5;
    if (idaAborted) return false;
  }
  return false;
}
function setMainState(c) {
  S_tw = c.tw; S_fl = c.fl; S_sl = c.sl; S_cp = c.cp;
  for (let j = 0; j < 6; j++) { S_pA[j] = c.pA[j]; S_pB[j] = c.pB[j]; }
}
// IDA* from the current main state. Returns move list or null (budget/depth out).
function idaStarMain(maxDepth, nodeLimit) {
  idaLimit = nodeLimit;
  let bound = hMain();
  while (bound <= maxDepth) {
    idaNodes = 0; idaAborted = false; idaMinNext = Infinity; idaFoundDepth = -1;
    if (dfsMain(0, bound, -1)) { totalNodes += idaNodes; return idaPath.slice(0, idaFoundDepth); }
    totalNodes += idaNodes;
    if (idaAborted) return null;
    if (idaMinNext === Infinity) return null;
    bound = idaMinNext;
  }
  return null;
}

// ---- Phase-2 IDA* (10 moves, from a G1 state) ----
let Q_cp = 0, Q_ud = 0, Q_sp = 0;
let qPath = new Array(20);
let qFoundDepth = -1;
let qNodes = 0, qLimit = 0, qAborted = false, qMinNext = 0;
function h2() {
  let h = T.cp10PDB[Q_cp];
  let v = T.ud10PDB[Q_ud]; if (v > h) h = v;
  v = T.sp10PDB[Q_sp]; if (v > h) h = v;
  v = T.cpSp10PDB[Q_cp * 24 + Q_sp]; if (v > h) h = v;
  v = T.udSp10PDB[Q_ud * 24 + Q_sp]; if (v > h) h = v;
  return h;
}
function dfsPhase2(g, bound, lastFace) {
  const h = h2();
  const f = g + h;
  if (f > bound) { if (f < qMinNext) qMinNext = f; return false; }
  if (h === 0) { qFoundDepth = g; return true; }
  if (++qNodes > qLimit) { qAborted = true; return false; }
  for (let i = 0; i < P2_N; i++) {
    const m = P2_MOVES[i];
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    if (OPP[face] === lastFace && face < lastFace) continue;
    const ocp = Q_cp, oud = Q_ud, osp = Q_sp;
    Q_cp = T.cp10[ocp * P2_N + i]; Q_ud = T.ud10[oud * P2_N + i]; Q_sp = T.sp10[osp * P2_N + i];
    qPath[g] = m;
    if (dfsPhase2(g + 1, bound, face)) return true;
    Q_cp = ocp; Q_ud = oud; Q_sp = osp;
    if (qAborted) return false;
  }
  return false;
}
function idaStarPhase2(cp, ud, sp, maxDepth, nodeLimit) {
  Q_cp = cp; Q_ud = ud; Q_sp = sp;
  qLimit = nodeLimit;
  let bound = h2();
  while (bound <= maxDepth) {
    qNodes = 0; qAborted = false; qMinNext = Infinity; qFoundDepth = -1;
    if (dfsPhase2(0, bound, -1)) { totalNodes += qNodes; return qPath.slice(0, qFoundDepth); }
    totalNodes += qNodes;
    if (qAborted) return null;
    if (qMinNext === Infinity) return null;
    bound = qMinNext;
  }
  return null;
}

// ---- Phase-1 collection: enumerate G1 states of depth exactly targetDepth ----
// A G1 state reached shallower than targetDepth is pruned (it was collected when
// targetDepth was smaller). By default we do not expand from a G1 state, but the
// pool builder passes pruneG1=false so paths may run through G1 to reach further
// G1 states (deduped by state in the pool).
let p1Path = new Array(13);
let p1Nodes = 0, p1Limit = 0, p1Aborted = false, p1Cap = 20000;
let p1Collected = [];
function h1() {
  // Phase-1 goal is twist=0, flip=0, slice solved; the combined orientation /
  // slice tables are lower bounds on that distance, so they belong here too.
  let h = T.twPDB[S_tw];
  let v = T.flPDB[S_fl]; if (v > h) h = v;
  v = T.slPDB[S_sl]; if (v > h) h = v;
  v = T.tfPDB[S_tw * 2048 + S_fl]; if (v > h) h = v;
  v = T.tsPDB[S_tw * 495 + S_sl]; if (v > h) h = v;
  v = T.fsPDB[S_fl * 495 + S_sl]; if (v > h) h = v;
  return h;
}
function dfsPhase1(g, depthLim, lastFace, targetDepth, pruneG1) {
  const isG1 = (S_tw === 0 && S_fl === 0 && S_sl === SLICE_SOLVED);
  if (isG1) {
    if (g === targetDepth) {
      p1Collected.push({ depth: g, path: p1Path.slice(0, g) });
      return p1Collected.length >= p1Cap;
    }
    if (pruneG1 !== false) return false; // do not expand from a G1 state
    // else: keep expanding through G1 to reach further G1 states
  }
  if (g >= depthLim) return false;
  if (g + h1() > depthLim) return false;
  if (++p1Nodes > p1Limit) { p1Aborted = true; return true; }
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    if (OPP[face] === lastFace && face < lastFace) continue;
    const otw = S_tw, ofl = S_fl, osl = S_sl;
    S_tw = T.twMove[otw * 18 + m]; S_fl = T.flMove[ofl * 18 + m]; S_sl = T.slMove[osl * 18 + m];
    p1Path[g] = m;
    const stop = dfsPhase1(g + 1, depthLim, face, targetDepth, pruneG1);
    S_tw = otw; S_fl = ofl; S_sl = osl;
    if (stop || p1Aborted) return true;
  }
  return false;
}

// ---- Two-phase search (own implementation): minimise total length ----
// Phase 1 builds a pool of G1 states (phase-1 depth d1 increasing, capped per
// level). Phase 2 then tries increasing total lengths L: for each pooled state
// it runs the phase-2 IDA* with the tight limit L - d1, so failed attempts are
// cheap and many states can be tried. The first L with a success is returned.
function twoPhase(rootCubie, nodeBudget) {
  const rootCoords = coordsOf(rootCubie);
  setMainState(rootCoords);
  const h1root = h1();
  const pool = [];
  const seen = new Set();
  const addToPool = (s) => {
    const cubie = applyMovesCubie(rootCubie, s.path);
    const c2 = phase2CoordsOf(cubie);
    const key = c2.cp * 967680 + c2.ud * 24 + c2.sp;
    if (seen.has(key)) return;
    seen.add(key);
    pool.push({ depth: s.depth, path: s.path, cp: c2.cp, ud: c2.ud, sp: c2.sp });
  };
  // Enumerate G1 states per phase-1 depth level into the pool (deduped by state).
  const enumerateLevel = (d1) => {
    p1Collected = []; p1Nodes = 0; p1Aborted = false;
    p1Limit = nodeBudget.phase1PerLevel;
    dfsPhase1(0, d1, -1, d1, false);
    totalNodes += p1Nodes;
    return p1Nodes;
  };
  let enumSpent = 0, p2Spent = 0;
  for (let d1 = h1root; d1 <= nodeBudget.maxD1; d1++) {
    if (enumSpent > nodeBudget.enumTotal) break;
    if (pool.length >= nodeBudget.poolCap) break;
    enumSpent += enumerateLevel(d1);
    for (const s of p1Collected) {
      addToPool(s);
      if (pool.length >= nodeBudget.poolCap) break;
    }
  }
  if (pool.length === 0 && nodeBudget.maxD1 < 12) {
    // No G1 state within maxD1 (rare): extend to depth 12 once.
    enumSpent += enumerateLevel(12);
    for (const s of p1Collected) addToPool(s);
  }
  for (let L = nodeBudget.minTotal; L <= nodeBudget.maxTotal; L++) {
    for (const g1 of pool) {
      if (p2Spent > nodeBudget.phase2Total) break;
      const lim = L - g1.depth;
      if (lim < 0) continue;
      Q_cp = g1.cp; Q_ud = g1.ud; Q_sp = g1.sp;
      if (lim < h2()) continue;
      const before = totalNodes;
      const sol2 = idaStarPhase2(g1.cp, g1.ud, g1.sp, lim, nodeBudget.phase2Each);
      p2Spent += totalNodes - before;
      if (sol2) return g1.path.concat(sol2);
    }
    if (p2Spent > nodeBudget.phase2Total) break;
  }
  // Safety net: shallowest pooled G1 state, phase 2 up to 18 (always solvable).
  if (pool.length === 0) return null;
  const g1 = pool[0];
  const sol2 = idaStarPhase2(g1.cp, g1.ud, g1.sp, 18, nodeBudget.safety);
  if (sol2) return g1.path.concat(sol2);
  const sol2b = idaStarPhase2(g1.cp, g1.ud, g1.sp, 20, nodeBudget.safety);
  if (sol2b) return g1.path.concat(sol2b);
  return null;
}

// ---- Per-cube driver ----
// Two-phase (total-length deepening) is the primary solver: the full-cube IDA*
// heuristic (~7-9) cannot reach optimal depth 15-18 in any feasible node count.
// A short IDA* lottery is only tried when the root heuristic is unusually high.
const B_LOTTERY = 800000;
const GLOBAL_NODE_CAP = 120000000;
const TP_BUDGET = { phase1PerLevel: 2000000, enumTotal: 8000000, phase2Each: 50000, phase2Total: 8000000, minTotal: 15, maxTotal: 24, maxD1: 12, poolCap: 60000, safety: 2000000 };
function solveCube(cubie) {
  const coords = coordsOf(cubie);
  setMainState(coords);
  if (hMain() >= 9 && totalNodes < GLOBAL_NODE_CAP) {
    const sol = idaStarMain(18, B_LOTTERY);
    if (sol) return { sol, method: 'ida-lottery' };
  }
  const sol = twoPhase(cubie, TP_BUDGET);
  if (sol) return { sol, method: 'twophase' };
  return { sol: null, method: 'failed' };
}

function main() {
  buildAll();
  const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(inputDir).sort();
  for (const id of ids) {
    const facelets = readFileSync(join(inputDir, id, 'cube.txt'), 'utf8').trim();
    const cubie = parseCube(facelets);
    let text = '\n';
    if (cubie) {
      const res = solveCube(cubie);
      if (res.sol) {
        const check = applyMovesCubie(cubie, res.sol);
        if (isSolvedCubie(check)) text = res.sol.map((m) => MOVE_NAMES[m]).join(' ') + '\n';
      }
    }
    mkdirSync(join(outputDir, id), { recursive: true });
    writeFileSync(join(outputDir, id, 'solution.txt'), text);
  }
}

export { buildAll, parseCube, coordsOf, phase2CoordsOf, setMainState, idaStarMain, twoPhase, hMain, h1, h2, MOVE_NAMES, applyMovesCubie, isSolvedCubie, applyMoveCubie, SLICE_SOLVED };
export function getTables() { return T; }
export function getTotalNodes() { return totalNodes; }

if (process.argv[1] && process.argv[1].endsWith('main.ts')) main();
