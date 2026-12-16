---
rg: 2
id: hyperbolic-group-factors-are-hereditarily-solid-citation
kind: route
title: Import Ozawa's solidity theorem and pass to matrix algebras and corners
target: hyperbolic-group-factors-are-hereditarily-solid
requires: []
---

**Input.** Ozawa, *Solid von Neumann algebras*, Theorem 1 (https://arxiv.org/abs/math/0302082): if `Lambda` is
word-hyperbolic and `A` is a diffuse von Neumann subalgebra of `L(Lambda)`, then `A' cap L(Lambda)` is injective. The paper does
not say so explicitly, but `A` is meant to have the same unit as `L(Lambda)`: the proof uses a unitary of `L(Lambda)` that
generates `A`. We use the theorem only in this form.

**Step 1: corners of `L(Lambda)`.** Let `p` be a nonzero projection in `L(Lambda)` and `A` a diffuse von Neumann subalgebra of
`p L(Lambda) p` with unit `p`. Then `L(Lambda)` is infinite-dimensional, so `Lambda` is infinite, so `L(Lambda)` is diffuse: a
minimal projection of a finite von Neumann algebra gives a nonzero finite-dimensional direct summand, hence a nonzero
finite-dimensional subrepresentation of the left regular representation, which an infinite group does not have. A corner of
a diffuse algebra is diffuse. If `p != 1`, put `A_2 = (1-p) L(Lambda) (1-p)`; if `p = 1`, put `A_2 = 0`. Then `A + A_2` is a
diffuse von Neumann subalgebra of `L(Lambda)` with unit 1. It contains `p`, so its relative commutant is the direct sum of
`A' cap p L(Lambda) p` and an algebra in the other corner. By Ozawa's theorem the sum is injective. A direct summand of an
injective algebra is injective.

**Step 2: matrix algebras.** Write `@` for the von Neumann tensor product. Let `Gamma` be hyperbolic and `k >= 1`. The group `Lambda = Gamma x S_(k+1)` is hyperbolic, because it
contains `Gamma` with finite index. The symmetric group `S_(k+1)` has an irreducible complex representation of dimension `k`
(the sign representation for `k = 1`, the standard representation for `k >= 2`). So there is a central projection `z_0` of
`C[S_(k+1)]` with `z_0 C[S_(k+1)]` isomorphic to `M_k(C)`, and

```text
(1 @ z_0) L(Lambda)  =  L(Gamma) @ z_0 C[S_(k+1)]  ~=  M_k(L(Gamma)) .
```

So `M_k(L(Gamma))` is a corner of `L(Lambda)`, and so is `N = q M_k(L(Gamma)) q`. For a nonzero projection `p in N`, `pNp` is a corner of
`L(Lambda)`. Step 1 applies. `QED`
