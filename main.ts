// Nonogram solver entry for make.fun nonogram-solver-01-run-20261202.
// One program answers 10 nonograms per set (mixed sizes 15-25, 20-30, 40-50,
// 60-70 per side), deterministic, budgeted by work (line solves), never by
// the wall clock, so two runs write byte-identical outputs.
//
// Method: a fast placement-counting line solver (forward/backward DP with
// counting, reusable scratch buffers), queue-based propagation to a fixed
// point, probing (each unknown cell tried both ways; a contradicting value is
// ruled out; cells both trials agree on are fixed), then depth-first search
// branching on the sparsest line (whole-line placements when few, else the
// most balanced unknown cell). Work is counted in line solves; each puzzle
// gets a budget by size tier, so the whole 10-puzzle set stays well inside
// the 60 s wall even on a much slower grader CPU.
//
// A puzzle the budget cannot finish is answered with its partial grid
// (unknown cells empty), a valid answer in the stated format, so every
// instance is always answered.
//
// Plain JavaScript in a .ts file (no TypeScript-only syntax), Node built-ins
// only, no network, no wall clock, no randomness: fully deterministic.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const EMPTY = 0;
const FILLED = 1;
const UNKNOWN = 2;

// ---------------------------------------------------------------------------
// Fast line solver: given a line (Int8Array of EMPTY/FILLED/UNKNOWN) and its
// clue (array of block lengths), writes the forced cells into out and reports
// whether the line is consistent. Optionally (wantCounts) also fills
// sc.fillCount with the number of placements covering each cell and returns
// the total placement count (capped). Deterministic.
// ---------------------------------------------------------------------------
// Fast line solver (validated: 20,000 random lines, 0 mismatches vs the
// kit's solveLine; see work/validate.mjs).
const MAXK = 80; // max blocks in a line (a 70-cell line holds at most 35)
const MAXL = 128; // max cells in a line (largest side is 70)

function makeScratch() {
  return {
    emptyBefore: new Int32Array(MAXL + 1),
    filledBefore: new Int32Array(MAXL + 1),
    fwd: new Int32Array((MAXK + 1) * (MAXL + 1)),
    bwd: new Int32Array((MAXK + 1) * (MAXL + 2)),
    fwdC: new Float64Array((MAXK + 1) * (MAXL + 1)), // counting DP (exact, capped)
    bwdC: new Float64Array((MAXK + 1) * (MAXL + 2)),
    canEmpty: new Uint8Array(MAXL),
    fillMark: new Int32Array(MAXL + 1),
    fillCount: new Float64Array(MAXL),
  };
}
function solveLineFast(line, clue, out, sc, wantCounts = false, CAPC = 1e9) {
  const L = line.length;
  const k = clue.length;
  const { emptyBefore, filledBefore, fwd, bwd, canEmpty, fillMark, fillCount, fwdC, bwdC } = sc;
  // Zero the DP regions this call uses (scratch is reused; entries never
  // written in a call, e.g. fwd[j][0] for j>=1, must read as 0).
  const W1z = L + 1;
  const W2z = L + 2;
  for (let j = 0; j <= k; j++) {
    fwd.fill(0, j * W1z, j * W1z + L + 1);
    bwd.fill(0, j * W2z, j * W2z + L + 2);
    fwdC.fill(0, j * W1z, j * W1z + L + 1);
    bwdC.fill(0, j * W2z, j * W2z + L + 2);
  }
  for (let i = 0; i < L; i++) {
    emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
    filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] === 0;
  const noFilled = (a, b) => filledBefore[b] - filledBefore[a] === 0;
  const W1 = L + 1;
  // Forward feasibility: fwd[j*(L+1)+i] = blocks 0..j-1 fit in [0,i).
  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
      const s = i - len;
      if (!ok && s >= 0 && noEmpty(s, i)) {
        if (j === 1) ok = fwd[s] === 1;
        else ok = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
      }
      fwd[base + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W1 + L] !== 1) return { ok: false, total: 0 };
  // Backward feasibility: bwd[j*(L+2)+i] = blocks j..k-1 fit in [i,L).
  const W2 = L + 2;
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W2;
    const next = (j + 1) * W2;
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FILLED && bwd[j * W2 + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && noEmpty(i, e)) {
        if (j === k - 1) ok = bwd[k * W2 + e] === 1;
        else ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
      }
      bwd[base + i] = ok ? 1 : 0;
    }
  }
  // Counting DP (for totals and fill fractions), saturated at CAPC.
  // Skipped unless wantCounts (propagation does not need it).
  const cap = (v) => (v > CAPC ? CAPC + 1 : v);
  let total = 0;
  if (wantCounts) {
    for (let i = 0; i <= L; i++) fwdC[i] = noFilled(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1;
      const prev = (j - 1) * W1;
      for (let i = 1; i <= L; i++) {
        let v = line[i - 1] !== FILLED ? fwdC[base + i - 1] : 0;
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          if (j === 1) v += fwdC[s];
          else if (s >= 1 && line[s - 1] !== FILLED) v += fwdC[prev + s - 1];
        }
        fwdC[base + i] = cap(v);
      }
    }
    total = fwdC[k * W1 + L];
    for (let i = 0; i <= L; i++) bwdC[k * W2 + i] = noFilled(i, L) ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const base = j * W2;
      const next = (j + 1) * W2;
      for (let i = L - 1; i >= 0; i--) {
        let v = line[i] !== FILLED ? bwdC[j * W2 + i + 1] : 0;
        const e = i + len;
        if (e <= L && noEmpty(i, e)) {
          if (j === k - 1) v += bwdC[k * W2 + e];
          else if (e < L && line[e] !== FILLED) v += bwdC[next + e + 1];
        }
        bwdC[base + i] = cap(v);
      }
    }
  }
  // Cells that may be empty; cells filled in some placement (with counts).
  for (let c = 0; c < L; c++) {
    canEmpty[c] = 0;
    if (line[c] !== FILLED) {
      for (let j = 0; j <= k; j++) {
        if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) { canEmpty[c] = 1; break; }
      }
    }
  }
  fillMark.fill(0, 0, L + 1);
  if (wantCounts) fillCount.fill(0, 0, L);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      fillMark[s]++;
      fillMark[e]--;
      if (wantCounts) {
        // Number of completions with block j at [s,e): left-count * right-count.
        const lc = j === 0 ? fwdC[s] : fwdC[j * W1 + s - 1];
        const rc = j === k - 1 ? bwdC[k * W2 + e] : bwdC[(j + 1) * W2 + e + 1];
        const w = cap(lc * rc);
        for (let c = s; c < e; c++) fillCount[c] = cap(fillCount[c] + w);
      }
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillMark[c];
    const f = run > 0;
    const e = canEmpty[c] === 1;
    if (!f && !e) return { ok: false, total };
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return { ok: true, total };
}
function countPlacementsFast(line, clue, sc, CAP = 64) {
  const L = line.length;
  const k = clue.length;
  const { emptyBefore, filledBefore, fwdC } = sc;
  const W1z = L + 1;
  for (let j = 0; j <= k; j++) fwdC.fill(0, j * W1z, j * W1z + L + 1);
  for (let i = 0; i < L; i++) {
    emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
    filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => emptyBefore[b] - emptyBefore[a] === 0;
  const noFilled = (a, b) => filledBefore[b] - filledBefore[a] === 0;
  const W1 = L + 1;
  const cap = (v) => (v > CAP ? CAP + 1 : v);
  for (let i = 0; i <= L; i++) fwdC[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let v = line[i - 1] !== FILLED ? fwdC[base + i - 1] : 0;
      const s = i - len;
      if (s >= 0 && noEmpty(s, i)) {
        if (j === 1) v += fwdC[s];
        else if (s >= 1 && line[s - 1] !== FILLED) v += fwdC[prev + s - 1];
      }
      fwdC[base + i] = cap(v);
    }
  }
  return fwdC[k * W1 + L];
}

// Enumerate all placements of a line's clue consistent with the line's known
// cells, up to LIMIT placements. Each placement is an Int8Array of FILLED/EMPTY.
function enumPlacements(line, clue, LIMIT) {
  const L = line.length;
  const k = clue.length;
  const out = [];
  const cur = new Int8Array(L).fill(EMPTY);
  const rec = (j, pos) => {
    if (out.length >= LIMIT) return;
    if (j === k) {
      for (let i = 0; i < L; i++) if (line[i] === FILLED && cur[i] !== FILLED) return;
      out.push(cur.slice());
      return;
    }
    const len = clue[j];
    let remaining = 0;
    for (let t = j; t < k; t++) remaining += clue[t];
    const latest = L - remaining - (k - j - 1);
    for (let s = pos; s <= latest; s++) {
      if (s > 0 && line[s - 1] === FILLED) continue;
      if (s + len < L && line[s + len] === FILLED) continue;
      let ok = true;
      for (let c = s; c < s + len; c++) if (line[c] === EMPTY) { ok = false; break; }
      if (!ok) continue;
      for (let c = s; c < s + len; c++) cur[c] = FILLED;
      rec(j + 1, s + len + 1);
      for (let c = s; c < s + len; c++) cur[c] = EMPTY;
      if (out.length >= LIMIT) return;
    }
  };
  rec(0, 0);
  return out;
}

// ---------------------------------------------------------------------------
// Puzzle helpers: parse puzzle.txt, verify a grid against the clues, render.
// ---------------------------------------------------------------------------
function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

function cluesOfLine(cells) {
  const out = [];
  let run = 0;
  for (const v of cells) {
    if (v === FILLED) run++;
    else if (run > 0) { out.push(run); run = 0; }
  }
  if (run > 0) out.push(run);
  return out;
}

function verifyGrid(p, grid) {
  for (let y = 0; y < p.height; y++) {
    const cells = [];
    for (let x = 0; x < p.width; x++) cells.push(grid[y * p.width + x]);
    const a = cluesOfLine(cells);
    const b = p.rows[y];
    if (a.length !== b.length) return false;
    for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  }
  for (let x = 0; x < p.width; x++) {
    const cells = [];
    for (let y = 0; y < p.height; y++) cells.push(grid[y * p.width + x]);
    const a = cluesOfLine(cells);
    const b = p.cols[x];
    if (a.length !== b.length) return false;
    for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  }
  return true;
}

function gridText(p, grid) {
  const lines = [];
  for (let y = 0; y < p.height; y++) {
    let s = '';
    for (let x = 0; x < p.width; x++) s += grid[y * p.width + x] === FILLED ? '#' : '.';
    lines.push(s);
  }
  return lines.join('\n') + '\n';
}

// ---------------------------------------------------------------------------
// Solver: queue propagation + probing + DFS branching. Work counted in line
// solves; the budget caps everything, so the run is deterministic.
// ---------------------------------------------------------------------------
const PLACE_LIMIT = 24;
const COUNT_CAP = 64;

function solvePuzzle(p, budget) {
  const W = p.width;
  const H = p.height;
  const { rows, cols } = p;
  const sc = makeScratch();
  const rowBuf = new Int8Array(W);
  const rowOut = new Int8Array(W);
  const colBuf = new Int8Array(H);
  const colOut = new Int8Array(H);
  let work = 0;
  let out = false;

  function propagate(g, dr, dc) {
    const rowDirty = new Uint8Array(H);
    const colDirty = new Uint8Array(W);
    const queue = [];
    const pushRow = (y) => { if (!rowDirty[y]) { rowDirty[y] = 1; queue.push(y); } };
    const pushCol = (x) => { if (!colDirty[x]) { colDirty[x] = 1; queue.push(-(x + 1)); } };
    if (dr) { for (let y = 0; y < H; y++) if (dr[y]) pushRow(y); }
    else { for (let y = 0; y < H; y++) pushRow(y); }
    if (dc) { for (let x = 0; x < W; x++) if (dc[x]) pushCol(x); }
    else { for (let x = 0; x < W; x++) pushCol(x); }
    let qi = 0;
    while (qi < queue.length) {
      if (work > budget) { out = true; return 'stuck'; }
      const e = queue[qi++];
      if (e >= 0) {
        const y = e;
        rowDirty[y] = 0;
        let unknown = 0;
        for (let x = 0; x < W; x++) { rowBuf[x] = g[y * W + x]; if (rowBuf[x] === UNKNOWN) unknown++; }
        if (unknown === 0) continue;
        work++;
        const r = solveLineFast(rowBuf, rows[y], rowOut, sc, false, 1);
        if (!r.ok) return 'contradiction';
        for (let x = 0; x < W; x++) if (rowOut[x] !== rowBuf[x]) { g[y * W + x] = rowOut[x]; pushCol(x); }
      } else {
        const x = -e - 1;
        colDirty[x] = 0;
        let unknown = 0;
        for (let y = 0; y < H; y++) { colBuf[y] = g[y * W + x]; if (colBuf[y] === UNKNOWN) unknown++; }
        if (unknown === 0) continue;
        work++;
        const r = solveLineFast(colBuf, cols[x], colOut, sc, false, 1);
        if (!r.ok) return 'contradiction';
        for (let y = 0; y < H; y++) if (colOut[y] !== colBuf[y]) { g[y * W + x] = colOut[y]; pushRow(y); }
      }
    }
    for (let i = 0; i < g.length; i++) if (g[i] === UNKNOWN) return 'stuck';
    return verifyGrid(p, g) ? 'solved' : 'contradiction';
  }

  function trial(g, cell, value) {
    const g2 = g.slice();
    g2[cell] = value;
    const dr = new Uint8Array(H);
    const dc = new Uint8Array(W);
    dr[(cell / W) | 0] = 1;
    dc[cell % W] = 1;
    const st = propagate(g2, dr, dc);
    return { grid: g2, status: st };
  }

  // Probing: line solving, then each unknown cell tried both ways; a
  // contradicting value is ruled out; cells both trials agree on are fixed.
  function probe(g) {
    let r = propagate(g, null, null);
    if (r !== 'stuck' || out) return r;
    for (let moved = true; moved;) {
      moved = false;
      for (let cell = 0; cell < g.length; cell++) {
        if (out) return 'stuck';
        if (g[cell] !== UNKNOWN) continue;
        const a = trial(g, cell, FILLED);
        if (a.status === 'solved') { g.set(a.grid); return 'solved'; }
        const b = trial(g, cell, EMPTY);
        if (out) return 'stuck';
        if (b.status === 'solved' && a.status === 'contradiction') { g.set(b.grid); return 'solved'; }
        if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
        let changed = false;
        if (a.status === 'contradiction') { g.set(b.grid); changed = true; }
        else if (b.status === 'contradiction') { g.set(a.grid); changed = true; }
        else {
          for (let i = 0; i < g.length; i++) {
            if (g[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) { g[i] = a.grid[i]; changed = true; }
          }
          if (changed) {
            r = propagate(g, null, null);
            if (r !== 'stuck') return r;
          }
        }
        if (changed) moved = true;
      }
    }
    return 'stuck';
  }

  function sparsestLine(g) {
    let best = null;
    for (let y = 0; y < H; y++) {
      let n = 0;
      let first = -1;
      for (let x = 0; x < W; x++) if (g[y * W + x] === UNKNOWN) { n++; if (first < 0) first = x; }
      if (n > 0 && (!best || n < best.unknown)) best = { isRow: true, index: y, unknown: n, first };
    }
    for (let x = 0; x < W; x++) {
      let n = 0;
      let first = -1;
      for (let y = 0; y < H; y++) if (g[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y; }
      if (n > 0 && (!best || n < best.unknown)) best = { isRow: false, index: x, unknown: n, first };
    }
    return best;
  }

  function lineCells(g, isRow, index, buf) {
    if (isRow) for (let x = 0; x < W; x++) buf[x] = g[index * W + x];
    else for (let y = 0; y < H; y++) buf[y] = g[y * W + index];
  }

  const visit = (g, depth) => {
    if (out) return null;
    // Probe at the root and every 4th depth: probing is powerful but pricey.
    const status = depth === 0 || depth % 4 === 0 ? probe(g) : propagate(g, null, null);
    if (out || status === 'contradiction') return null;
    if (status === 'solved') return g;
    const sp = sparsestLine(g);
    if (!sp) return null;
    const L = sp.isRow ? W : H;
    const clue = sp.isRow ? rows[sp.index] : cols[sp.index];
    const buf = new Int8Array(L);
    lineCells(g, sp.isRow, sp.index, buf);
    const count = countPlacementsFast(buf, clue, sc, COUNT_CAP);
    work++;
    if (count > 1 && count <= PLACE_LIMIT) {
      const placements = enumPlacements(buf, clue, PLACE_LIMIT);
      work += placements.length;
      for (const p of placements) {
        const g2 = g.slice();
        if (sp.isRow) for (let x = 0; x < W; x++) g2[sp.index * W + x] = p[x];
        else for (let y = 0; y < H; y++) g2[y * W + sp.index] = p[y];
        const sol = visit(g2, depth + 1);
        if (sol) return sol;
        if (out) return null;
      }
      return null;
    }
    const outBuf = new Int8Array(L);
    const r = solveLineFast(buf, clue, outBuf, sc, true, 1000000);
    work += 2;
    let bestCell = -1;
    let bestScore = Infinity;
    let bestFrac = 0.5;
    if (r.ok && r.total > 0) {
      for (let i = 0; i < L; i++) {
        if (buf[i] !== UNKNOWN) continue;
        const frac = sc.fillCount[i] / r.total;
        const s = Math.abs(frac - 0.5);
        if (s < bestScore) { bestScore = s; bestCell = i; bestFrac = frac; }
      }
    }
    if (bestCell < 0) bestCell = sp.first;
    const cell = sp.isRow ? sp.index * W + bestCell : bestCell * W + sp.index;
    const order = bestFrac >= 0.5 ? [FILLED, EMPTY] : [EMPTY, FILLED];
    for (const v of order) {
      const g2 = g.slice();
      g2[cell] = v;
      const sol = visit(g2, depth + 1);
      if (sol) return sol;
      if (out) return null;
    }
    return null;
  };

  const start = new Int8Array(W * H).fill(UNKNOWN);
  const sol = visit(start, 0);
  return { grid: sol ?? start, solved: sol !== null, work };
}

// Work budget by size tier (max side). Small puzzles solve in under a
// thousand line solves; the 40-50 tier needs up to ~75k on the practice set;
// the 60-70 tier does not finish under DFS/probing, so it gets a small
// budget just to try. Total worst-case work across a set is ~380k line
// solves, about 12 s on this machine and far inside the 60 s wall.
function budgetFor(p) {
  const m = Math.max(p.width, p.height);
  if (m <= 30) return 10000;
  if (m <= 50) return 200000;
  return 10000;
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const p = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const { grid, solved } = solvePuzzle(p, budgetFor(p));
  // Always write an answer in the stated format; unsolved puzzles get the
  // partial grid with unknown cells empty.
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(p, grid));
}
