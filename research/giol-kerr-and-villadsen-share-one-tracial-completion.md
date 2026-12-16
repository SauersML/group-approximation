---
rg: 2
id: giol-kerr-and-villadsen-share-one-tracial-completion
kind: claim
title: "The crossed products of Giol and Kerr and all Villadsen algebras of the first type that are not Z-stable have one and the same tracial completion"
---

**ESTABLISHED (2026-12-16)** by `giol-kerr-and-villadsen-share-one-tracial-comp-pf`.

Let `S` be the Poulsen simplex, and let `(R_S, S)` be the hyperfinite tracially complete C\*-algebra with trace simplex `S` of Carrión, Castillejos, Evington, Gabe,
Schafhauser, Tikuisis and White ([arXiv 2310.20594](https://arxiv.org/abs/2310.20594)). For each of the following C\*-algebras `A` the uniform tracial completion with respect to all
traces is isomorphic to `(R_S, S)`:

1. the crossed products `C(X) ⋊ Z` of the minimal subshifts of Giol and Kerr;
2. more generally `C(X) ⋊ G`, if `G` is a countably infinite group all of whose conjugacy classes are finite, for example an abelian one, and `X` is a free minimal
   compact metrizable `G`-space with more than one invariant measure that is a factor of a shift with moving alphabet over a uniquely ergodic system, as in `shifts-with-moving-alphabet-have-poulsen-measures`;
3. the Villadsen algebras of the first type that are not `Z`-stable;
4. the simple unital AF algebras with trace simplex `S`.

So the answer to Problem XXXV of Schafhauser, Tikuisis and White is yes (`stw99-problem-xxxv-giol-kerr-tracial-completion`).

**What this means.** The algebras in 1 can have a radius of comparison as large as one likes (Giol and Kerr, Theorem 2.2), those in 4 have radius zero, and the K-theory of the algebras is
different too. The tracial completion sees nothing of this. For all these algebras it is one single object.

**What was known, and what we add.** Most of this is in print.

- G. A. Elliott and Z. Niu, [*Uniform measure equivalence relations, hyperfiniteness, and Cartan pairs*](https://arxiv.org/abs/2611.40364), arXiv 2611.40364, 30 November 2026, Remark 8.9: for a free minimal system of Giol and Kerr with positive radius of comparison they identify the tracial completion of the crossed product with that of a simple unital
  AF algebra with the same trace simplex. They use the two theorems that we use too, Vaccaro ([arXiv 2604.24682](https://arxiv.org/abs/2604.24682), Theorem A) and the classification in
  [arXiv 2310.20594](https://arxiv.org/abs/2310.20594), Theorem C. They do not say which simplex it is.
- G. A. Elliott, C. G. Li and Z. Niu ([arXiv 2209.10649](https://arxiv.org/abs/2209.10649), Theorem 4.5): for the Villadsen algebras in question it is the Poulsen simplex. In Remark 4.7 they compare the systems of Giol and Kerr with
  the full shift, whose simplex is the Poulsen simplex.

We add one step: the invariant measures of the systems of Giol and Kerr form the Poulsen simplex (`shifts-with-moving-alphabet-have-poulsen-measures`). We did not know Remark 8.9 when we first
wrote this page.
