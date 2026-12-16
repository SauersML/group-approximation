---
rg: 2
id: left-engel-elements-of-infinite-order-force-b1-zero-proof
kind: route
title: The elements on which a cocycle vanishes form a subgroup, and this subgroup swallows everything that sinks under one of its elements of infinite order
target: left-engel-elements-of-infinite-order-force-b1-zero
requires: []
---

Notation as in the claim. Let `U` be the ring of operators affiliated with the von Neumann algebra of `G`. The group acts on `U` from the left. A *cocycle* is a map `c : G → U` with `c(gh) = c(g) + g c(h)`. By Peterson and Thom (arXiv:0708.4327, Theorem 2.2), `β(G)` is the dimension of `H¹(G; U)`.

If `g ∈ G` has infinite order, then `g - 1` is invertible in `U`: no nonzero vector of `ℓ²(G)` is fixed by `g`, and an element of the von Neumann algebra of `G` with zero kernel is invertible in `U`.

**Step 1. The subgroup of a cocycle.** Let `c` be a cocycle and `K = {g ∈ G : c(g) = 0}`. This is a subgroup.

> **(∗)** *If `k ∈ K` has infinite order and `g⁻¹kg ∈ K`, then `g ∈ K`.*

Put `k' = g⁻¹kg`. Then `kg = gk'`. The left side gives `c(kg) = c(k) + k c(g) = k c(g)`, the right side `c(gk') = c(g) + g c(k') = c(g)`. So `(k - 1)c(g) = 0`, and hence `c(g) = 0`.

**Step 2. What sinks is swallowed.** Let `y ∈ K` have infinite order, and let `x` sink under `y`. Then `x ∈ K`.

Let `u_0 = x`, `u_(k+1) = [u_k, y]` and `u_n = 1`. We show `u_k ∈ K` for `k = n, n - 1, ..., 0`. For `k = n` this is clear. Let `u_(k+1) ∈ K`. By definition

    u_(k+1) = u_k⁻¹ y⁻¹ u_k y,   so   u_k⁻¹ y⁻¹ u_k = u_(k+1) y⁻¹ ∈ K.

The element `y⁻¹` lies in `K` and has infinite order. By (∗), `u_k ∈ K`.

**Step 3. Part 1.** Let `c` be any cocycle. Put `ξ = (y - 1)⁻¹c(y)`. The cocycle `c'(g) = c(g) - (g - 1)ξ` differs from `c` by an inner cocycle, and `c'(y) = 0`. By Step 2 the subgroup `K` of `c'` contains all elements that sink under `y`, so it contains generators of `G`, and `c' = 0`. Every cocycle is inner, `H¹(G; U) = 0`, and `β(G) = 0`.

**Step 4. Part 2.** If `m = 1`, the group is cyclic, hence amenable, and `β(G) = 0`. Let `m ≥ 2`. As in Step 3 we may assume `c(g_1) = 0`. If `g_i ∈ K`, then `g_(i+1) ∈ K` by Step 2, because `g_i` has infinite order. So all generators lie in `K`, and `c = 0`.

*The other direction.* Let all `g_i` have infinite order, let `c(g_i) = 0`, and let `x = g_i` sink under `z = g_(i+1)`. Put `ξ = (z - 1)⁻¹c(z)`. The cocycle `c(g) - (g - 1)ξ` vanishes at `z`, so by Step 2 also at `x`. Hence `(x - 1)ξ = c(x) = 0`, so `ξ = 0` and `c(z) = 0`.

**Step 5. The corollary.** If `y` is a left Engel element of infinite order, all elements of `G` sink under `y`, and `β(G) = 0` by part 1. The second statement follows. A torsion-free Engel group with `β > 0` would be a torsion group, hence trivial, but the trivial group has `β = 0`.

**Remark.** Let `y` have infinite order. The computation in Step 2 works for every subgroup `K ≠ G` that contains `y`, not only for the subgroup of a cocycle. If elements that sink under `y` generate `G`, one of them, `x`, is not in `K`. Take the largest `k` with `u_k ∉ K`; then `u_k⁻¹⟨y⟩u_k ⊂ K`, so `u_k⁻¹Ku_k ∩ K` is infinite. By Lemma 5.2 of Peterson and Thom, `⟨y⟩` is then weakly q-normal (*wq*-normal) in `G`. So part 1 also follows from their Theorem 5.6, which gives `β(G) ≤ β(⟨y⟩) = 0`. The proof above is theirs, written out for this case.
