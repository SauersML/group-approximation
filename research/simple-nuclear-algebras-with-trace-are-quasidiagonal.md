---
rg: 2
id: simple-nuclear-algebras-with-trace-are-quasidiagonal
kind: claim
title: "Every unital simple separable nuclear C*-algebra with a trace is quasidiagonal, and so are all its traces, without the UCT"
---

**Status here, 2026-12-16: open; known with the UCT.** The statement below is Theorem 1.3 of Huaxin Lin, [*C\*-algebras of Essentially Tracially Rank One*](https://arxiv.org/abs/2610.14711), arXiv 2610.14711, 10 October 2026. We could not follow one step of the proof in version 1 (Theorem 10.9, the use of Lemma 10.3), so we do not count this theorem as established here; it may well be true. For algebras that satisfy the universal coefficient theorem (UCT) it is a theorem of Tikuisis, White and Winter, [arXiv 1509.08318](https://arxiv.org/abs/1509.08318), Theorem A and Corollary B.

Let `A` be a unital simple separable nuclear C\*-algebra. Then every tracial state on `A` is quasidiagonal. If `A` has a
tracial state, then `A` is quasidiagonal.

A C\*-algebra is *quasidiagonal* if it can be mapped to matrix algebras in a way that is almost multiplicative and almost
isometric. The point of the statement is that the UCT is not needed.

**What it would give.**

- A unital simple separable nuclear C\*-algebra that is stably finite has a tracial state, by Haagerup and by Blackadar and
  Handelman. So it is quasidiagonal. This is the unital simple case of the question of Blackadar and Kirchberg
  (`stw99-problem-vii-blackadar-kirchberg`), and of `stw99-problem-ix1-nuclear-faithful-trace-quasidiagonal`.
- The same holds for every simple separable nuclear stably finite `A` such that `A ⊗ K` contains a nonzero projection
  (Lin, Remark 13.12).
- Every finite strongly self-absorbing C\*-algebra is quasidiagonal: `stw99-problem-xiv-finite-ssa-quasidiagonal`.

**What it would leave open:** algebras that are not simple, and simple algebras without projections in `A ⊗ K`.

## Attempts

* *Earlier wording of this page (16 December 2026), replaced on the same day:* "ESTABLISHED (2026-12-16) by `simple-nuclear-quasidiagonal-via-lin`. ... The new point is that the UCT is not needed."
