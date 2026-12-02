# Nonogram Solver

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/oliversmith74928-oss/nonogram-solver-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/oliversmith74928-oss/nonogram-solver-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A from-scratch nonogram solver for the make.fun bounty
`nonogram-solver-01-run-20261202`.

## How it works

- Each row/column is solved exactly with a small automaton DP: forward and
  backward reachability over block states gives every forced cell, so line
  solving is exact, not a heuristic.
- Propagation runs to a fixpoint over a dirty-line queue, then search kicks
  in: branch on the placements of the most constrained line (fewest unknown
  cells), backtracking on contradiction. If a line has too many placements,
  branch on a single cell instead.
- Deterministic: the search is budgeted by node counts, never by wall time,
  so two runs produce byte-identical output.

## Run

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Reads `/input/<id>/puzzle.txt` for `i001`..`i010` (or
`$MAKEFUN_INPUT_DIR`) and writes `/output/<id>/solution.txt` for each.
Node 22, built-ins only, no dependencies.
