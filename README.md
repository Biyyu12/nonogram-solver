# Nonogram Solver — make.fun entry

A deterministic nonogram solver for
[nonogram-solver-01-run-20261202](https://make.fun/bounty/nonogram-solver-01-run-20261202):
one program answers 10 nonograms per set (mixed sizes 15–25, 20–30, 40–50,
60–70 per side) in a single 60 s run, writing `/output/<id>/solution.txt`
for every instance.

## Method

- A fast placement-counting line solver (forward/backward DP with counting,
  reusable scratch buffers, no allocation in the hot path).
- Queue-based propagation to a fixed point.
- Probing: each unknown cell is tried both ways; a contradicting value is
  ruled out, and cells both trials agree on are fixed.
- Depth-first search branching on the sparsest line: whole-line placements
  when few, else the most balanced unknown cell (fill fraction closest to 1/2).
- Work is counted in line solves and each puzzle gets a budget by size tier,
  so the whole set stays well inside the 60 s wall even on a much slower
  grader CPU. No wall clock, no randomness, no environment reads: two runs
  write byte-identical outputs.
- A puzzle the budget cannot finish is answered with its partial grid
  (unknown cells empty), a valid answer in the stated format, so every
  instance is always answered.

## Results (practice set, official checker)

- 6/10 solved = **600,000 / 1,000,000** (house baseline line-guess 1.0.0
  scores 200,000). The four 60–70 puzzles do not finish under
  DFS/probing — line solving fixes almost nothing on random grids that
  large, placement counts run to 10^5+ per line, and local search plateaus
  far from a solution — so they are answered with their partial grids.
- Fresh generated sets (kit's own generator, new seeds): 6/10, 6/10, 5/10
  (mean 566,667). The 40–50 tier occasionally draws a puzzle whose probe
  fixes almost nothing; those need more search than the budget allows.
- Runtime on the practice set: ~3.5 s locally; two runs byte-identical.

## Run

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

`main.ts` is plain JavaScript (no TypeScript-only syntax), Node built-ins
only, nothing to install.
