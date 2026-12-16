---
rg: 2
id: hyperbolic-group-factors-are-hereditarily-solid
kind: claim
title: "Every corner of every matrix algebra over the von Neumann algebra of a word-hyperbolic group is hereditarily solid"
distinct_from:
  solid-algebras-normalize-kazhdan-commutants: "That is a consequence of hereditary solidity; this says which group algebras have the property."
---

Let `Gamma` be a word-hyperbolic group, `k >= 1`, and `q` a nonzero projection in `M_k(L(Gamma))`. Then
`N = q M_k(L(Gamma)) q` is hereditarily solid: for every nonzero projection `p in N` and every diffuse von Neumann subalgebra
`A` of `pNp` with unit `p`, the algebra `A' cap pNp` is amenable (injective).

**Source.** N. Ozawa, *Solid von Neumann algebras*, Acta Math. 192 (2004), 111--117, https://arxiv.org/abs/math/0302082.
Theorem 1, verbatim: "The group von Neumann algebra LG of a hyperbolic group G is solid." The definition there: a von
Neumann algebra `M` is solid if for any diffuse von Neumann subalgebra `A` in `M`, the relative commutant `A' cap M` is
injective. Subalgebras there are unital: the proof uses that `A` has the same unit as `M`, and without this the
statement would fail. The trace on `N` is the normalized restriction of the canonical trace, which is faithful and normal.
The passage to matrix algebras and corners is elementary and is proved in the route.
