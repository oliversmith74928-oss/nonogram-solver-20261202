// Nonogram solver: exact line solving by a small automaton DP (forward/backward
// reachability gives every forced cell), iterated to a fixpoint, then search:
// branch on the placements of the most constrained line, backtracking on
// contradiction. Deterministic: work is budgeted by node counts, never by time.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------- line automaton ----------
// States for a clue of k blocks: for block j, (j,0),(j,1),...,(j,len[j]-1),
// then one SEP_j state per block ("block j just finished, the next cell must
// be empty"), then one final state (k,0). The separator states are what keep
// two blocks from touching. transE/transF give the next state or -1.
type Auto = { size: number; transE: Int32Array; transF: Int32Array };
const autoCache = new Map<number[], Auto>();

function buildAuto(clue: number[]): Auto {
  const hit = autoCache.get(clue);
  if (hit) return hit;
  const k = clue.length;
  const base: number[] = new Array(k + 1);
  let s = 0;
  for (let j = 0; j < k; j++) { base[j] = s; s += clue[j]!; }
  base[k] = s;
  const sepBase = s; // SEP_j lives at sepBase + j
  const fin = s + k;
  const size = s + k + 1;
  const transE = new Int32Array(size).fill(-1);
  const transF = new Int32Array(size).fill(-1);
  for (let j = 0; j < k; j++) {
    const len = clue[j]!;
    const sep = sepBase + j;
    const nextBetween = j + 1 < k ? base[j + 1]! : fin; // state (j+1, 0)
    for (let t = 0; t < len; t++) {
      const id = base[j]! + t;
      if (t === 0) transE[id] = id; // stay between blocks
      // filled: advance inside the block, or finish it (separator required next)
      transF[id] = t + 1 < len ? id + 1 : sep;
    }
    transE[sep] = nextBetween; // the mandatory empty cell after the block
  }
  transE[fin] = fin;
  const auto: Auto = { size, transE, transF };
  autoCache.set(clue, auto);
  return auto;
}

// Solve one line exactly. known[i] in {UNKNOWN,FILLED,EMPTY}.
// Returns forced[i] (-1 unknown, FILLED, EMPTY) or null on contradiction.
// Scratch buffers are reused across calls (never re-entered).
let fScratch = new Uint8Array(0);
let bScratchA = new Uint8Array(0);
let bScratchB = new Uint8Array(0);
// Exact line-solve cache. The outer key is the clue array's identity (the
// same array object is passed for a given line every time); the inner key
// is a 32-bit FNV-1a hash of the known pattern, with collisions resolved by
// an exact byte comparison, so a hit is always exact. Bounded size: once
// full, new entries are not added; insertion order is deterministic, so the
// bound cannot change results between runs. The same (line, pattern) pair
// is solved over and over across search nodes, so this is the main speedup.
const LINE_CACHE_MAX = 200000;
type LineCacheEntry = { pat: Uint8Array; forced: Int8Array | null };
const lineCache = new Map<number[], Map<number, LineCacheEntry[]>>();
let lineCacheSize = 0;
function solveLine(clue: number[], known: Uint8Array, forced: Int8Array): boolean {
  let byClue = lineCache.get(clue);
  if (byClue === undefined) { byClue = new Map(); lineCache.set(clue, byClue); }
  let h = 0x811c9dc5;
  for (let i = 0; i < known.length; i++) { h ^= known[i]!; h = Math.imul(h, 0x01000193); }
  const list = byClue.get(h);
  if (list !== undefined) {
    for (const e of list) {
      if (e.pat.length !== known.length) continue;
      let eq = true;
      for (let i = 0; i < known.length; i++) { if (e.pat[i] !== known[i]) { eq = false; break; } }
      if (eq) {
        if (e.forced === null) return false;
        forced.set(e.forced);
        return true;
      }
    }
  }
  const r = solveLineInner(clue, known, forced);
  if (lineCacheSize < LINE_CACHE_MAX) {
    const e: LineCacheEntry = { pat: known.slice(), forced: r ? forced.slice(0, known.length) : null };
    if (list !== undefined) list.push(e); else byClue.set(h, [e]);
    lineCacheSize++;
  }
  return r;
}
function solveLineInner(clue: number[], known: Uint8Array, forced: Int8Array): boolean {
  const n = known.length;
  const auto = buildAuto(clue);
  const { size, transE, transF } = auto;
  // N positions: the n real cells plus a forced-empty sentinel, which lets a
  // block ending on the last cell close through its separator state.
  const N = n + 1;
  const need = (N + 1) * size;
  if (fScratch.length < need) fScratch = new Uint8Array(need * 2);
  const F = fScratch.subarray(0, need);
  F.fill(0);
  if (bScratchA.length < size) {
    bScratchA = new Uint8Array(size * 2);
    bScratchB = new Uint8Array(size * 2);
  }
  let bNext = bScratchA.subarray(0, size);
  let bCur = bScratchB.subarray(0, size);
  F[0] = 1; // state (0,0)
  for (let p = 0; p < N; p++) {
    const row = p * size;
    const nxt = (p + 1) * size;
    const v = p < n ? known[p]! : EMPTY; // sentinel cell is forced empty
    const allowE = v !== FILLED;
    const allowF = v !== EMPTY;
    for (let st = 0; st < size; st++) {
      if (!F[row + st]!) continue;
      if (allowE) { const t = transE[st]!; if (t >= 0) F[nxt + t] = 1; }
      if (allowF) { const t = transF[st]!; if (t >= 0) F[nxt + t] = 1; }
    }
  }
  if (!F[N * size + size - 1]) return false; // final state unreachable
  bNext.fill(0);
  bNext[size - 1] = 1;
  for (let p = N - 1; p >= 0; p--) {
    const v = p < n ? known[p]! : EMPTY;
    const allowE = v !== FILLED;
    const allowF = v !== EMPTY;
    const fRow = p * size;
    let canE = false;
    let canF = false;
    bCur.fill(0);
    for (let st = 0; st < size; st++) {
      let ok = false;
      if (allowE) {
        const t = transE[st]!;
        if (t >= 0 && bNext[t]) { ok = true; if (F[fRow + st]) canE = true; }
      }
      if (allowF) {
        const t = transF[st]!;
        if (t >= 0 && bNext[t]) { ok = true; if (F[fRow + st]) canF = true; }
      }
      bCur[st] = ok ? 1 : 0;
    }
    if (p < n) {
      if (!canE && !canF) return false;
      forced[p] = canE ? (canF ? -1 : EMPTY) : FILLED;
    }
    const tmp = bNext;
    bNext = bCur;
    bCur = tmp;
  }
  return true;
}

// ---------- puzzle + propagation ----------
type Puzzle = {
  w: number; h: number;
  rowClues: number[][]; colClues: number[][];
};

function propagate(puz: Puzzle, grid: Uint8Array, seeds: number[] | null): boolean {
  const { w, h } = puz;
  const total = h + w;
  const inQ = new Uint8Array(total);
  const queue: number[] = [];
  if (seeds) {
    for (const s of seeds) { queue.push(s); inQ[s] = 1; }
  } else {
    for (let i = 0; i < total; i++) { queue.push(i); inQ[i] = 1; }
  }
  const line = new Uint8Array(Math.max(w, h));
  const forced = new Int8Array(Math.max(w, h));
  let head = 0;
  while (head < queue.length) {
    const id = queue[head++]!;
    inQ[id] = 0;
    let clue: number[];
    let n: number;
    let isRow: boolean;
    if (id < h) { isRow = true; clue = puz.rowClues[id]!; n = w; }
    else { isRow = false; clue = puz.colClues[id - h]!; n = h; }
    // Gather the line's known cells. A fully known line must still be solved:
    // it is only validated when a solve sees all its cells, and the last cell
    // is usually set by a crossing line.
    if (isRow) {
      const r = id;
      for (let c = 0; c < w; c++) line[c] = grid[r * w + c]!;
    } else {
      const c = id - h;
      for (let r = 0; r < h; r++) line[r] = grid[r * w + c]!;
    }
    if (!solveLine(clue, line.subarray(0, n), forced)) return false;
    for (let i = 0; i < n; i++) {
      const f = forced[i]!;
      if (f < 0) continue;
      if (isRow) {
        const idx = id * w + i;
        if (grid[idx] === UNKNOWN) {
          grid[idx] = f;
          const cid = h + i;
          if (!inQ[cid]) { queue.push(cid); inQ[cid] = 1; }
        }
      } else {
        const idx = i * w + (id - h);
        if (grid[idx] === UNKNOWN) {
          grid[idx] = f;
          if (!inQ[i]) { queue.push(i); inQ[i] = 1; }
        }
      }
    }
  }
  return true;
}

function countUnknown(grid: Uint8Array): number {
  let u = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) u++;
  return u;
}

// ---------- placement enumeration (branching) ----------
// Enumerate placements of a line consistent with known cells, up to cap+1.
// Returns the placements (each a Uint8Array of FILLED/EMPTY) or null when
// there are more than cap.
function enumPlacements(clue: number[], known: Uint8Array, cap: number): Uint8Array[] | null {
  const n = known.length;
  const k = clue.length;
  const out: Uint8Array[] = [];
  const cur = new Uint8Array(n).fill(EMPTY);
  // suffixMin[j] = cells needed from block j on (blocks + mandatory gaps).
  const suffixMin = new Array<number>(k + 1);
  suffixMin[k] = 0;
  for (let j = k - 1; j >= 0; j--) suffixMin[j] = suffixMin[j + 1]! + clue[j]! + (j + 1 < k ? 1 : 0);
  // Prefix counts of known FILLED / EMPTY cells, so gap and block checks are O(1).
  const prefF = new Int32Array(n + 1);
  const prefE = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) {
    prefF[i + 1] = prefF[i]! + (known[i] === FILLED ? 1 : 0);
    prefE[i + 1] = prefE[i]! + (known[i] === EMPTY ? 1 : 0);
  }
  const noFilled = (a: number, b: number): boolean => prefF[b]! - prefF[a]! === 0;
  const noEmpty = (a: number, b: number): boolean => prefE[b]! - prefE[a]! === 0;
  let over = false;
  // Work budget: the DFS tree can be exponential when valid placements are
  // rare (many doomed partial placements). Bail out instead of hanging; the
  // caller then falls back to cell branching. Deterministic: step-counted.
  let steps = 0;
  const STEP_LIMIT = 8000;
  function rec(j: number, pos: number): void {
    if (over) return;
    if (++steps > STEP_LIMIT) { over = true; return; }
    if (j === k) {
      if (pos < n && !noFilled(pos, n)) return; // tail cells must be empty-able (pos can exceed n)
      out.push(cur.slice());
      if (out.length > cap) over = true;
      return;
    }
    const len = clue[j]!;
    const lastStart = n - suffixMin[j]!;
    for (let s = pos; s <= lastStart; s++) {
      if (s > 0 && known[s - 1] === FILLED) break; // separator must be empty-able
      if (!noFilled(pos, s)) continue; // gap cells must be empty-able
      if (!noEmpty(s, s + len)) continue; // block cells must be fillable
      if (s + len < n && known[s + len] === FILLED) continue; // separator after block
      for (let i = s; i < s + len; i++) cur[i] = FILLED;
      rec(j + 1, s + len + 1);
      for (let i = s; i < s + len; i++) cur[i] = EMPTY;
      if (over) return;
      if (known[s] === FILLED) break; // this filled cell must be covered; later starts miss it
    }
  }
  rec(0, 0);
  return over ? null : out;
}

// ---------- line marginals (placement counting) ----------
// Per-cell P(filled) over all placements of a line consistent with known
// cells, via forward/backward counting on the same automaton. Returns null
// when no placement exists. Counts are float64; only ratios matter.
function lineMarginals(clue: number[], known: Uint8Array): Float64Array | null {
  const n = known.length;
  const auto = buildAuto(clue);
  const { size, transE, transF } = auto;
  const N = n + 1; // + sentinel empty cell
  const FC = new Float64Array((N + 1) * size);
  FC[0] = 1;
  for (let p = 0; p < N; p++) {
    const v = p < n ? known[p]! : EMPTY;
    const allowE = v !== FILLED;
    const allowF = v !== EMPTY;
    const row = p * size;
    const nxt = (p + 1) * size;
    for (let st = 0; st < size; st++) {
      const f = FC[row + st]!;
      if (f === 0) continue;
      if (allowE) { const t = transE[st]!; if (t >= 0) FC[nxt + t] += f; }
      if (allowF) { const t = transF[st]!; if (t >= 0) FC[nxt + t] += f; }
    }
  }
  const total = FC[N * size + size - 1]!;
  if (total === 0) return null;
  const BC = new Float64Array((N + 1) * size);
  BC[N * size + size - 1] = 1;
  for (let p = N - 1; p >= 0; p--) {
    const v = p < n ? known[p]! : EMPTY;
    const allowE = v !== FILLED;
    const allowF = v !== EMPTY;
    const row = p * size;
    const nxt = (p + 1) * size;
    for (let st = 0; st < size; st++) {
      let b = 0;
      if (allowE) { const t = transE[st]!; if (t >= 0) b += BC[nxt + t]!; }
      if (allowF) { const t = transF[st]!; if (t >= 0) b += BC[nxt + t]!; }
      BC[row + st] = b;
    }
  }
  const out = new Float64Array(n);
  for (let p = 0; p < n; p++) {
    const v = known[p]!;
    if (v === FILLED) { out[p] = 1; continue; }
    if (v === EMPTY) { out[p] = 0; continue; }
    const row = p * size;
    const nxt = (p + 1) * size;
    let fillWays = 0;
    for (let st = 0; st < size; st++) {
      const f = FC[row + st]!;
      if (f === 0) continue;
      const t = transF[st]!;
      if (t >= 0) fillWays += f * BC[nxt + t]!;
    }
    out[p] = fillWays / total;
  }
  return out;
}

// Root marginal tables (per puzzle), from the fixpoint grid: rowP[r][c] and
// colP[c][r] are the per-line fill probabilities. Used only to ORDER branches
// (never to force cells), so staleness as the search progresses is harmless.
let rootRowP: Float64Array[] = [];
let rootColP: Float64Array[] = [];

function computeRootMarginals(puz: Puzzle, grid: Uint8Array): void {
  const { w, h } = puz;
  rootRowP = [];
  rootColP = [];
  const line = new Uint8Array(Math.max(w, h));
  for (let r = 0; r < h; r++) {
    for (let c = 0; c < w; c++) line[c] = grid[r * w + c]!;
    rootRowP.push(lineMarginals(puz.rowClues[r]!, line.subarray(0, w)) ?? new Float64Array(w).fill(0.5));
  }
  for (let c = 0; c < w; c++) {
    for (let r = 0; r < h; r++) line[r] = grid[r * w + c]!;
    rootColP.push(lineMarginals(puz.colClues[c]!, line.subarray(0, h)) ?? new Float64Array(h).fill(0.5));
  }
}

// Log tables for placement scoring, derived from the root marginals once per
// puzzle: rowCrossLogP[r][c] = log P(cell (r,c) filled) from column c's view,
// rowCrossLog1P the log of the complement; colCross* the transpose. Scoring a
// placement is then just additions, with no Math.log per placement.
let rowCrossLogP: Float64Array[] = [];
let rowCrossLog1P: Float64Array[] = [];
let colCrossLogP: Float64Array[] = [];
let colCrossLog1P: Float64Array[] = [];

function computeScoreTables(puz: Puzzle): void {
  const { w, h } = puz;
  const clog = (p: number): number => {
    const q = p < 1e-9 ? 1e-9 : p > 1 - 1e-9 ? 1 - 1e-9 : p;
    return Math.log(q);
  };
  rowCrossLogP = [];
  rowCrossLog1P = [];
  colCrossLogP = [];
  colCrossLog1P = [];
  for (let r = 0; r < h; r++) {
    const lp = new Float64Array(w);
    const l1 = new Float64Array(w);
    for (let c = 0; c < w; c++) {
      const p = rootColP[c] ? rootColP[c]![r]! : 0.5;
      lp[c] = clog(p);
      l1[c] = clog(1 - p);
    }
    rowCrossLogP.push(lp);
    rowCrossLog1P.push(l1);
  }
  for (let c = 0; c < w; c++) {
    const lp = new Float64Array(h);
    const l1 = new Float64Array(h);
    for (let r = 0; r < h; r++) {
      const p = rootRowP[r] ? rootRowP[r]![c]! : 0.5;
      lp[r] = clog(p);
      l1[r] = clog(1 - p);
    }
    colCrossLogP.push(lp);
    colCrossLog1P.push(l1);
  }
}

// Total number of placements of a line consistent with known cells, via the
// forward counting DP (polynomial, unlike enumerating them). Reused scratch.
let fcScratch = new Float64Array(0);
// Exact placement-total cache: same scheme as the line-solve cache (clue
// identity + FNV-1a hash of the known pattern, exact byte verification on
// hit, bounded size). placementTotal runs for every line at every search
// node and dominated the per-node cost on the big puzzles.
const PT_CACHE_MAX = 200000;
const ptCache = new Map<number[], Map<number, { pat: Uint8Array; total: number }[]>>();
let ptCacheSize = 0;
function placementTotal(clue: number[], known: Uint8Array): number {
  let byClue = ptCache.get(clue);
  if (byClue === undefined) { byClue = new Map(); ptCache.set(clue, byClue); }
  let h = 0x811c9dc5;
  for (let i = 0; i < known.length; i++) { h ^= known[i]!; h = Math.imul(h, 0x01000193); }
  const list = byClue.get(h);
  if (list !== undefined) {
    for (const e of list) {
      if (e.pat.length !== known.length) continue;
      let eq = true;
      for (let i = 0; i < known.length; i++) { if (e.pat[i] !== known[i]) { eq = false; break; } }
      if (eq) return e.total;
    }
  }
  const total = placementTotalInner(clue, known);
  if (ptCacheSize < PT_CACHE_MAX) {
    const e = { pat: known.slice(), total };
    if (list !== undefined) list.push(e); else byClue.set(h, [e]);
    ptCacheSize++;
  }
  return total;
}
function placementTotalInner(clue: number[], known: Uint8Array): number {
  const n = known.length;
  const auto = buildAuto(clue);
  const { size, transE, transF } = auto;
  const N = n + 1; // + sentinel empty cell
  const need = (N + 1) * size;
  if (fcScratch.length < need) fcScratch = new Float64Array(need * 2);
  const FC = fcScratch.subarray(0, need);
  FC.fill(0);
  FC[0] = 1;
  for (let p = 0; p < N; p++) {
    const v = p < n ? known[p]! : EMPTY;
    const allowE = v !== FILLED;
    const allowF = v !== EMPTY;
    const row = p * size;
    const nxt = (p + 1) * size;
    for (let st = 0; st < size; st++) {
      const f = FC[row + st]!;
      if (f === 0) continue;
      if (allowE) { const t = transE[st]!; if (t >= 0) FC[nxt + t] += f; }
      if (allowF) { const t = transF[st]!; if (t >= 0) FC[nxt + t] += f; }
    }
  }
  return FC[N * size + size - 1]!;
}

// ---------- search ----------
// Global work budget for the whole run (search calls, counted at the top of
// search so contradictions count too). Shared across puzzles: easy ones use
// almost none, leaving the rest for the hard ones.
let callsLeft = 0;
let puzzleCallsLeft = 0;
let aborted = false;
let bestGrid: Uint8Array | null = null;
let bestUnknown = Infinity;

function search(puz: Puzzle, gridIn: Uint8Array, seeds: number[] | null): Uint8Array | null {
  if (aborted) return null;
  // Count EVERY call (including ones that contradict immediately): a
  // contradiction still pays for a propagation, so only counting survivors
  // lets the wall budget blow up unboundedly.
  if (callsLeft-- <= 0 || puzzleCallsLeft-- <= 0) { aborted = true; return null; }
  const grid = gridIn.slice();
  if (!propagate(puz, grid, seeds)) return null;
  const u = countUnknown(grid);
  if (u === 0) return grid;
  if (u < bestUnknown) { bestUnknown = u; bestGrid = grid.slice(); }
  const { w, h } = puz;
  // Branch line: maximize unknowns per log placements. The counting DP gives
  // each line's exact placement total cheaply; a line with few placements
  // and many unknowns is both cheap to branch on and fixes a lot per level.
  // (Plain fewest-placements picks nearly-determined lines that fix almost
  // nothing; plain most-unknowns picks lines with astronomical counts.)
  const line = new Uint8Array(Math.max(w, h));
  let bi = -1; let bScore = -1; let bIsRow = true; let bTotal = 0;
  const consider = (total: number, u: number, idx: number, isRow: boolean): void => {
    if (u === 0 || total <= 1) return;
    const score = u / Math.log(total + 1);
    if (score > bScore) { bScore = score; bi = idx; bIsRow = isRow; bTotal = total; }
  };
  for (let r = 0; r < h; r++) {
    let c = 0;
    for (let x = 0; x < w; x++) if (grid[r * w + x] === UNKNOWN) c++;
    if (c === 0) continue;
    for (let x = 0; x < w; x++) line[x] = grid[r * w + x]!;
    consider(placementTotal(puz.rowClues[r]!, line.subarray(0, w)), c, r, true);
  }
  for (let c = 0; c < w; c++) {
    let n = 0;
    for (let r = 0; r < h; r++) if (grid[r * w + c] === UNKNOWN) n++;
    if (n === 0) continue;
    for (let r = 0; r < h; r++) line[r] = grid[r * w + c]!;
    consider(placementTotal(puz.colClues[c]!, line.subarray(0, h)), n, c, false);
  }
  if (bi < 0) {
    // No branchable line (should not happen while unknowns remain): branch
    // on the first unknown cell in the whole grid.
    for (let idx = 0; idx < grid.length; idx++) {
      if (grid[idx] !== UNKNOWN) continue;
      const r = Math.floor(idx / w);
      const c = idx % w;
      for (const v of [FILLED, EMPTY]) {
        const child = grid.slice();
        child[idx] = v;
        const res = search(puz, child, [r, h + c]);
        if (res) return res;
        if (aborted) return null;
      }
      return null;
    }
    return null;
  }
  let clue: number[];
  let n: number;
  if (bIsRow) { clue = puz.rowClues[bi]!; n = w; for (let c = 0; c < w; c++) line[c] = grid[bi * w + c]!; }
  else { clue = puz.colClues[bi]!; n = h; for (let r = 0; r < h; r++) line[r] = grid[r * w + bi]!; }
  const placements = bTotal <= 20000
    ? enumPlacements(clue, line.subarray(0, n), Math.ceil(bTotal))
    : null;
  if (placements !== null) {
    const lp = bIsRow ? rowCrossLogP[bi]! : colCrossLogP[bi]!;
    const l1 = bIsRow ? rowCrossLog1P[bi]! : colCrossLog1P[bi]!;
    const scored = placements.map((pl) => {
      let s = 0;
      for (let i = 0; i < n; i++) s += pl[i] === FILLED ? lp[i]! : l1[i]!;
      return { pl, s };
    });
    scored.sort((a, b) => {
      if (b.s !== a.s) return b.s - a.s;
      for (let i = 0; i < n; i++) {
        const d = a.pl[i]! - b.pl[i]!;
        if (d !== 0) return d;
      }
      return 0;
    });
    for (const { pl } of scored) {
      const child = grid.slice();
      const seeds2: number[] = [];
      if (bIsRow) {
        for (let c = 0; c < w; c++) {
          if (child[bi * w + c] === UNKNOWN) { child[bi * w + c] = pl[c]!; seeds2.push(h + c); }
        }
      } else {
        for (let r = 0; r < h; r++) {
          if (child[r * w + bi] === UNKNOWN) { child[r * w + bi] = pl[r]!; seeds2.push(r); }
        }
      }
      const res = search(puz, child, seeds2);
      if (res) return res;
      if (aborted) return null;
    }
    return null;
  }
  // Too many placements: branch on one cell of the line, the one whose
  // combined (row+column) marginal is most extreme, likeliest value first.
  let cell = -1;
  let bestConf = -1;
  let bestVal = FILLED;
  for (let i = 0; i < n; i++) {
    if (line[i] !== UNKNOWN) continue;
    const pOwn = bIsRow
      ? (rootRowP[bi] ? rootRowP[bi]![i]! : 0.5)
      : (rootColP[bi] ? rootColP[bi]![i]! : 0.5);
    const pCross = bIsRow
      ? (rootColP[i] ? rootColP[i]![bi]! : 0.5)
      : (rootRowP[i] ? rootRowP[i]![bi]! : 0.5);
    const a = Math.max(1e-9, Math.min(1 - 1e-9, pOwn));
    const b = Math.max(1e-9, Math.min(1 - 1e-9, pCross));
    const p = (a * b) / (a * b + (1 - a) * (1 - b));
    const conf = Math.abs(p - 0.5);
    if (conf > bestConf) { bestConf = conf; cell = i; bestVal = p >= 0.5 ? FILLED : EMPTY; }
  }
  for (const v of [bestVal, bestVal === FILLED ? EMPTY : FILLED]) {
    const child = grid.slice();
    let seedRow: number;
    let seedCol: number;
    if (bIsRow) { child[bi * w + cell] = v; seedRow = bi; seedCol = h + cell; }
    else { child[cell * w + bi] = v; seedRow = cell; seedCol = h + bi; }
    // Seed both lines through the cell: the branched line must be re-checked
    // against its clue now that the cell is set.
    const res = search(puz, child, [seedRow, seedCol]);
    if (res) return res;
    if (aborted) return null;
  }
  return null;
}

// How many cells a root propagation leaves unknown. Puzzles it constrains
// more are more likely to be solvable, so they get the budget first.
function rootUnknowns(puz: Puzzle): number {
  const grid = new Uint8Array(puz.w * puz.h);
  if (!propagate(puz, grid, null)) return 0;
  return countUnknown(grid);
}

function solvePuzzle(puz: Puzzle, nodeCap: number): Uint8Array {
  // Per-puzzle cap (nodeCap) AND the shared global budget both bound the
  // work; whichever runs out first aborts this puzzle's search.
  puzzleCallsLeft = nodeCap;
  aborted = false;
  bestGrid = null;
  bestUnknown = Infinity;
  const start = new Uint8Array(puz.w * puz.h);
  // Root marginals for branch ordering, from the propagated fixpoint grid.
  const root = start.slice();
  propagate(puz, root, null);
  computeRootMarginals(puz, root);
  computeScoreTables(puz);
  const solved = search(puz, start, null);
  const grid = solved ?? bestGrid ?? start;
  const out = new Uint8Array(grid.length);
  for (let i = 0; i < grid.length; i++) out[i] = grid[i] === FILLED ? FILLED : EMPTY;
  return out;
}

// ---------- I/O ----------
function parsePuzzle(text: string): Puzzle {
  const lines = text.split('\n');
  const [w, h] = lines[0]!.trim().split(/\s+/).map(Number);
  const clueOf = (line: string): number[] => {
    const t = line.trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rowClues: number[][] = [];
  const colClues: number[][] = [];
  for (let r = 0; r < h!; r++) rowClues.push(clueOf(lines[1 + r] ?? '0'));
  for (let c = 0; c < w!; c++) colClues.push(clueOf(lines[1 + h! + c] ?? '0'));
  return { w: w!, h: h!, rowClues, colClues };
}

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const ids = readdirSync(IN).sort();
const parsed = ids.map((id) => ({
  id,
  puz: parsePuzzle(readFileSync(join(IN, id, 'puzzle.txt'), 'utf8')),
}));
// Smallest first so the big ones get whatever budget is left; within a
// size tier, most root-constrained first (lowest unknown fraction) because
// those are the most likely to be solvable within the budget.
const withRoot = parsed.map((p) => ({ ...p, ru: rootUnknowns(p.puz) }));
const tier = (area: number): number => (area < 1000 ? 0 : area <= 2500 ? 1 : 2);
withRoot.sort((a, b) =>
  tier(a.puz.w * a.puz.h) - tier(b.puz.w * b.puz.h) ||
  a.ru / (a.puz.w * a.puz.h) - b.ru / (b.puz.w * b.puz.h) ||
  a.puz.w * a.puz.h - b.puz.w * b.puz.h ||
  (a.id < b.id ? -1 : 1),
);
const puzzles = withRoot;
// Work budget (search calls, never wall time): a timed-out run scores
// nothing, so the whole set must finish well inside the 60 s wall even if
// every puzzle burns its cap. A single global budget is shared across the
// set, plus a per-puzzle cap by size tier so one hard puzzle cannot eat it
// all: small puzzles need only a few hundred calls, medium ones (40-50 a
// side) are the most likely to be solvable and get the most, and the big
// ones (60-70) get a small cap each.
const TOTAL_CALLS = 50000;
callsLeft = TOTAL_CALLS;
const puzzleCap = (area: number): number => {
  if (area < 1000) return 2000;
  if (area <= 2500) return 30000;
  return 1000;
};
for (const { id, puz } of puzzles) {
  const share = puzzleCap(puz.w * puz.h);
  const solved = solvePuzzle(puz, share);
  const rows: string[] = [];
  for (let r = 0; r < puz.h; r++) {
    let row = '';
    for (let c = 0; c < puz.w; c++) row += solved[r * puz.w + c] === FILLED ? '#' : '.';
    rows.push(row);
  }
  mkdirSync(join(OUT, id), { recursive: true });
  writeFileSync(join(OUT, id, 'solution.txt'), rows.join('\n') + '\n');
}
