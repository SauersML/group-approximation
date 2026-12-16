---
rg: 2
id: simple-nuclear-algebras-with-trace-are-quasidiagonal
kind: claim
title: "Every unital simple separable nuclear C*-algebra with a trace is quasidiagonal, and so are all its traces, without the UCT"
---

**ESTABLISHED (2026-12-16)** by `simple-nuclear-quasidiagonal-via-lin`.

Let `A` be a unital simple separable nuclear C\*-algebra. Then every tracial state on `A` is quasidiagonal. If `A` has a
tracial state, then `A` is quasidiagonal.

A C\*-algebra is *quasidiagonal* if it can be mapped to matrix algebras in a way that is almost multiplicative and almost
isometric. For algebras that satisfy the universal coefficient theorem (UCT) this was a theorem of Tikuisis, White and
Winter. The new point is that the UCT is not needed.

**What it gives.**

- A unital simple separable nuclear C\*-algebra that is stably finite has a tracial state, by Haagerup and by Blackadar and
  Handelman. So it is quasidiagonal. This is the unital simple case of the question of Blackadar and Kirchberg
  (`stw99-problem-vii-blackadar-kirchberg`), and of `stw99-problem-ix1-nuclear-faithful-trace-quasidiagonal`.
- The same holds for every simple separable nuclear stably finite `A` such that `A ⊗ K` contains a nonzero projection
  (Lin, Remark 13.12).
- Every finite strongly self-absorbing C\*-algebra is quasidiagonal: `stw99-problem-xiv-finite-ssa-quasidiagonal`.

**Still open:** algebras that are not simple, and simple algebras without projections in `A ⊗ K`.
