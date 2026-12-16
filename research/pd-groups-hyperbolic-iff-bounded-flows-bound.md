---
rg: 2
id: pd-groups-hyperbolic-iff-bounded-flows-bound
kind: claim
title: A Poincare duality group of dimension n is hyperbolic exactly when its homology in degree n-2 with bounded coefficients vanishes, so in dimension 3 exactly when every bounded flow is a boundary
---

Let `G` be a Poincare duality group of dimension `n >= 2` over `Z`, and let `l^oo(G)` be the `G`-module of bounded real functions on `G`.

**Theorem.** `G` is word-hyperbolic if and only if `H_(n-2)(G; l^oo(G)) = 0`.

**What it says.** Homology with coefficients in `l^oo(G)` is the uniformly finite homology of Block and Weinberger: cycles are
infinite, with bounded coefficients.
- *Dimension 2.* `H_0(G; l^oo(G)) = 0` means that `G` is not amenable. So a Poincare duality group of dimension 2 is hyperbolic or amenable.
- *Dimension 3.* A cycle in degree 1 is a bounded flow without sources or sinks on the Cayley graph. So a Poincare duality group of dimension 3 is
  hyperbolic exactly when every bounded flow is the boundary of a bounded 2-chain. With Cannon's conjecture
  (`torsion-free-cannon-conjecture-holds`), this singles out the closed hyperbolic 3-manifold groups among all Poincare duality groups of dimension 3.

**Lemma 1 (known; proved again in the route).** Let `G` be of type `FP_2` over `Z`, acting freely and cocompactly on a connected 2-complex `X`
with `H_1(X; Z) = 0` whose 1-skeleton is a Cayley graph. If every edge loop bounds a real 2-chain of norm at most a constant times its length, then `G` is
hyperbolic.

**What is known and what is added.**
- Lemma 1 is contained in Theorem 4.1 of N. Petrosyan and V. Vankov, *Hyperbolicity and bounded-valued cohomology*, arXiv:2211.15575, for
  type `FP_2` over `Q`. For finitely presented groups it is due to Gersten. The rectangle inequality in our proof is one of Bowditch's
  axioms for area. It is proved for `FP_2` complexes, in another way, in arXiv:2405.19866, Proposition 5.3.
- The characterization by degree two is due to Gersten for finitely presented groups (see I. Mineyev, *Bounded cohomology characterizes hyperbolic
  groups*, Quart. J. Math. 53 (2002), Theorem 1) and to Petrosyan and Vankov for type `FP_2` over `Q` (Theorem 4.7). They use bounded cochains with
  values in the space of bounded sequences. Here the values are real numbers.
- Petrosyan and Vankov use the same duality in the top degree (Lemma 5.5). This is the case `n = 2`. The dichotomy in dimension 2 is
  also in Kielak and Kropholler, arXiv:2008.07812.
- Added here: duality in degree `n-2`, and the reading in dimension 3. We found no source that states it (searches of 2026-12-16, not
  exhaustive).

**Status.** Proved in `pd-groups-hyperbolic-iff-bounded-flows-bound-proof`. Finite presentation is not assumed.
