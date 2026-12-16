---
rg: 2
id: arveson-hyperrigidity-fails-for-commutative-algebras
kind: claim
title: "Arveson's hyperrigidity conjecture fails for finite-dimensional operator systems in commutative C*-algebras (Bilich and Scherer)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Boris Bilich and Marcel Scherer, [*Commutative counterexamples to Arveson's hyperrigidity conjecture*](https://arxiv.org/abs/2610.26556), arXiv 2610.26556v1, 19 October 2026, Theorem 1.1 and Corollary 3.3.

**Statement.** There are a number `d` and a compact convex set `K` in `R^d` whose set `X` of extreme points is closed, such that the following holds for the space `S` of complex-valued affine functions on `K`, restricted to `X`.
1. Every irreducible representation of `C(X)` is a boundary representation for `S`: the point evaluation has no other unital completely positive extension from `S`.
2. `S` is not hyperrigid in `C(X)`: some representation of `C(X)` on a Hilbert space can be replaced by another unital completely positive map that agrees with it on `S`.

There are also infinite-dimensional examples: for `1 < p < 2` the continuous affine functions on the set of all real sequences `x` with `‖x‖_p ≤ 1` and `|x_k| ≤ 1/k` for all `k`.

**The question it answers.** Arveson's hyperrigidity conjecture had been disproved by Bilich and Dor-On for noncommutative C*-algebras. The commutative case is settled here, with the answer no.

**What it gives us.** Checking the points one by one is not enough to control completely positive maps, even for affine functions on a compact convex set in a space of finite dimension. The explicit example has `d = 129`; the authors optimize it to 57.
