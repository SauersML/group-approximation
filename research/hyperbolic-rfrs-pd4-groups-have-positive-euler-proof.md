---
rg: 2
id: hyperbolic-rfrs-pd4-groups-have-positive-euler-proof
kind: route
title: If the Euler characteristic were zero, the group would fibre virtually with a hyperbolic 3-manifold group as kernel, and Mostow rigidity would give a flat
target: hyperbolic-rfrs-pd4-groups-have-positive-euler
requires: [singer-conjecture-in-dimension-four, virtually-rfrs-pd3-groups-are-3-manifold-groups]
---

**Results used.**
1. *Singer in dimension four* (`singer-conjecture-in-dimension-four`): the L2-Betti numbers of a finite aspherical Poincare complex of dimension 4 vanish outside degree 2.
2. *Fibring.* S. P. Fisher, G. Italiano, D. Kielak, arXiv:2506.14666, the corollary on dimension four in the introduction: if the first and second L2-Betti numbers of an RFRS Poincare duality group of dimension 4 are 0, a subgroup of finite index maps onto `Z` and
   the kernel is an orientable Poincare duality group of dimension 3 over `Z`.
3. `virtually-rfrs-pd3-groups-are-3-manifold-groups`, which does not assume finite presentation.
4. Geometrization, and Mostow rigidity: a closed aspherical 3-manifold whose group contains no `Z^2` is hyperbolic, and the outer automorphism group of its group is finite.

**Proof.** `D` is torsion-free and hyperbolic, so it has a finite classifying space, which is a Poincare complex of dimension 4. The Euler characteristic is multiplied by the index when we pass to a subgroup of finite index, so we may assume that `D` is RFRS and
orientable. By 1, `chi(D) = b_2^(2)(D) >= 0`. Suppose that `chi(D) = 0`. Then all L2-Betti numbers of `D` are 0.

By 2 there are a subgroup `D_0` of finite index in `D` and a map of `D_0` onto `Z` whose kernel `K` is an orientable Poincare duality group of dimension 3. `K` is a subgroup of an RFRS group, so it is RFRS. By 3 it is the fundamental group of a closed aspherical 3-manifold. `D` is hyperbolic,
so `K` contains no `Z^2`. By 4 this manifold is hyperbolic and `Out(K)` is finite.

Let `t` in `D_0` map to a generator of `Z`. For some `k > 0` conjugation by `t^k` is an inner automorphism of `K`, say conjugation by `g` in `K`. Then `s = g^{-1} t^k` commutes with every element of `K`, and `s` maps to `k`, which is not 0. So no power of `s` except the trivial one lies in
`K`, and `s` together with any element of `K` other than 1 generates a `Z^2` in `D`. That is impossible in a hyperbolic group. So `chi(D) > 0`. QED

**Remark (ga-radical).** Thurston's theorem for fibred 3-manifolds is enough in place of full geometrization. The proof of 3 gives a subgroup of finite index in `K` that is the group of a fibred closed 3-manifold. It contains a characteristic subgroup `K_1` of finite index in `K`, which is normal
in `D_0`, and the last step works with `K_1` in place of `K`.
