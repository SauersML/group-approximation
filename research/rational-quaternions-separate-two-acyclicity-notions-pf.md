---
rg: 2
id: rational-quaternions-separate-two-acyclicity-notions-pf
kind: route
title: "A p-adic representation with a nonzero bounded class of degree two stays nonzero on the adelic group and on its lattice of rational points"
target: rational-quaternions-separate-two-acyclicity-notions
requires: [rational-rotations-have-no-bounded-cohomology]
---

[FM] is Monod, [arXiv:2407.01709v3](https://arxiv.org/abs/2407.01709v3); [Mo] is Monod's book, Springer Lecture Notes 1758.

Let `𝔾` be the algebraic group over `Q` of the quaternions of norm one. By definition `Γ = 𝔾(Q)`. The group `𝔾` is simply connected and almost `Q`-simple, and `𝔾(R) = SU(2)` is compact.

**Part 1** is `rational-rotations-have-no-bounded-cohomology`, for `K = Q` and this `𝔾`.

**Part 2.** Let `p` be an odd prime. The quaternion algebra splits over `Q_p`, so `𝔾(Q_p)` is isomorphic to `SL_2(Q_p)`. By [FM, Proposition C] there is an irreducible continuous unitary representation `π` of `G_p = SL_2(Q_p)` with

    H_cb^2(G_p; π) ≠ 0.

The Hilbert space of `π` is separable, since `π` is irreducible and `G_p` is a separable group. It is reflexive, so it is a separable dual module.

*From `G_p` to the adeles.* Let `G = 𝔾(A)` be the group over the adeles of `Q`. It is a product `G = G_p x G'`, where `G'` is the restricted product over the other places. Let `G` act on `π` through the projection to `G_p`. The composition `G_p -> G -> G_p` is the identity. So the inflation

    H_cb^2(G_p; π) -> H_cb^2(G; π)

has a left inverse, the restriction to `G_p`. So it is injective, and `H_cb^2(G; π) ≠ 0`.

*From the adeles to `Γ`.* `Γ` is a lattice in `G` (Borel). For a lattice the restriction

    H_cb^n(G; V) -> H_b^n(Γ; V)

is injective for every continuous unitary representation `V` of `G` on a separable Hilbert space, in every degree. This is well known [Mo, Section 8.6]; here is the argument. Both sides are computed by the complex of bounded continuous maps `f: G^(n+1) -> V` (this is standard, see Chapters 4 to 7 of [Mo]; it holds for `G` and for every closed subgroup): on the left one takes the invariants of `G`, on the right the invariants of `Γ`, and the restriction is the inclusion. Let `μ` be the invariant probability measure on `G/Γ`. For a `Γ`-invariant `f` put

    (T f)(x) = integral over G/Γ of  g f(g^{-1} x)  dμ(g).

This makes sense: if we replace `g` by `g c` with `c` in `Γ`, then `g c f(c^{-1} g^{-1} x) = g f(g^{-1} x)`. The map `T f` is bounded, it is continuous by dominated convergence, and it is `G`-invariant because `μ` is. `T` commutes with the coboundary, and `T f = f` if `f` is `G`-invariant. So `T` induces a left inverse of the restriction.

Hence `H_b^2(Γ; π) ≠ 0`. ∎

**Remark.** The same proof gives more examples. Let `𝔾` be simply connected and almost simple over a number field `K`, and compact at all archimedean places. If some completion `𝔾(K_v)` has a separable continuous unitary representation `π` with `H_cb^n(𝔾(K_v); π) ≠ 0` for some `n > 0`, then `𝔾(K)` is boundedly acyclic, but not separably boundedly acyclic.
