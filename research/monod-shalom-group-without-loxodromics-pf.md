---
rg: 2
id: monod-shalom-group-without-loxodromics-pf
kind: route
title: Project to the star of a vertex and average over the amenable edge groups; then climb an infinite tower of cyclic amalgams or HNN extensions over the free group
target: monod-shalom-group-without-loxodromics
requires: []
---

**Conventions.** A *dual Banach `G`-module* is a dual space `V = (V_*)^*` on which `G` acts by the adjoints of an isometric linear action on `V_*`. For example `ℓ^2(G)`. An `n`-cochain of `G` with values in `V` is a map `c: G^{n+1} → V` with `c(kg_0, ..., kg_n) = k c(g_0, ..., g_n)`. Its coboundary is the alternating sum over the omitted points. `H^n_b(G; V)` is computed by the bounded cochains, and also by the bounded alternating ones. A *mean* on a set `X` is a finitely additive probability measure `m` on all subsets. If `φ: X → V` is bounded, `∫ φ dm` is the element of `V` with `<∫ φ dm, w> = ∫ <φ(x), w> dm(x)` for `w` in `V_*`. Its norm is at most `sup |φ|`, and `g ∫ φ dm = ∫ gφ dm` for `g` in `G`.

## Step 1. Proof of Theorem 1

Let `c: A^{n+1} → V` be a bounded alternating cocycle of `A`, `n ≥ 2`.

**The star of `v`.** Let `E` be the set of the edges at `v`, and let `S` be the disjoint union of `A` and `E`. The group `A` acts on `S`. We attach to every `s` in `S` a mean `m_s` on `A` such that `m_{as} = a m_s` for all `a` in `A`:
- for `s` in `A`, `m_s` is the point mass at `s`;
- in every `A`-orbit in `E` choose an edge `e`. Its stabilizer `A_e` is amenable. Let `m_e` be a mean on `A_e`, seen as a mean on `A`, that is invariant under left multiplication by `A_e`. Put `m_{ae} = a m_e`. This does not depend on the choice of `a`.

**Extension of `c` to `S`.** For `s_0, ..., s_n` in `S` and a permutation `σ` of `0, ..., n`, integrate `c(x_0, ..., x_n)` over each variable `x_j` with respect to `m_{s_j}`, one variable after the other, in the order given by `σ`. Let `f(s_0, ..., s_n)` be the average of the results over all `σ`. Then:
1. `f` is equivariant under `A`, and `|f| ≤ sup |c|`.
2. `f` is alternating, because `c` is, and because we average over all orders. So `f(s_0, ..., s_n) = 0` if two of the `s_j` are equal.
3. `f` is a cocycle. Indeed, take `n+2` points of `S`, and average over all orders of `n+2` variables the iterated integrals of `dc = 0`. In the `j`-th term of `dc` the variable `x_j` does not occur. Integrating over it changes nothing, and the order of the other variables runs uniformly through all orders. So the `j`-th term gives `(-1)^j f(s_0, ..., ŝ_j, ..., s_{n+1})`, and the sum is 0.
4. `f = c` on `A^{n+1}`.

**All vertices in the orbit of `v`.** For `w = hv` let `S_w` be the disjoint union of the coset `hA` and the set of the edges at `w`. Then `S_w = h S`. Put `f_w(s_0, ..., s_n) = h f(h^{-1}s_0, ..., h^{-1}s_n)`. By 1 this does not depend on the choice of `h`. For `g` in `G` let `p_w(g)` in `S_w` be
- the element `g` itself, if `gv = w` (then `g` is in `hA`);
- otherwise the first edge on the path from `w` to `gv`.

Then `p_{kw}(kg) = k p_w(g)` and `f_{kw}(ks_0, ..., ks_n) = k f_w(s_0, ..., s_n)` for all `k` in `G`. Define

`F(g_0, ..., g_n) = Σ_w f_w(p_w(g_0), ..., p_w(g_n))`, the sum over all `w` in the orbit of `v`.

**At most one term is not zero.** By 2, a non-zero term at `w` needs `n+1` different values `p_w(g_j)`. Let `w' ≠ w` be another vertex of the orbit. At most one of these values is the first edge from `w` towards `w'`. So for at least `n ≥ 2` indices `j` the path from `w'` to `g_j v` passes through `w`. For these `j` the values `p_{w'}(g_j)` are all equal to the first edge from `w'` towards `w`. So the term at `w'` is zero.

Hence `F` is well defined, and `sup |F| ≤ sup |c|`. It is alternating and equivariant under `G`. It is a cocycle, because every `f_w` is one (for given `n+2` points only finitely many `w` give a non-zero term in any of the `n+2` sums).

**Restriction to `A`.** Let all `g_j` be in `A`. Then `g_j v = v`. For `w ≠ v` all `p_w(g_j)` are equal, and the term is zero. For `w = v` we have `p_v(g_j) = g_j`, and the term is `c(g_0, ..., g_n)` by 4. So `F = c` on `A^{n+1}`, and the two norms are equal. ∎

## Step 2. Towers

**Lemma 2.** Let `A_0 ⊂ A_1 ⊂ A_2 ⊂ ...` be groups with union `G`. Suppose that each `A_{i+1}` acts on a tree such that `A_i` is the stabilizer of a vertex `v_i`, and that the stabilizers in `A_i` of the edges at `v_i` are amenable. If `H^n_b(A_0; ℓ^2(A_0)) ≠ 0` for some `n ≥ 2`, then `H^n_b(G; ℓ^2(G)) ≠ 0`.

*Proof.* Let `c_0` be a bounded alternating cocycle of `A_0` with values in `ℓ^2(A_0)` that is not the coboundary of a bounded cochain. We see `ℓ^2(A_0)` as the subspace of `V = ℓ^2(G)` of the functions that vanish outside of `A_0`. It is invariant under `A_0`, and the orthogonal projection `P` onto it commutes with `A_0`. By Theorem 1, applied to `A_{i+1}`, `A_i` and `V`, there are bounded cocycles `c_i` of `A_i` with values in `V`, all with the same norm, such that `c_{i+1}` extends `c_i`. Together they define a bounded cocycle `c` of `G`. If `c = db` with a bounded cochain `b` of `G`, then `P b`, restricted to `A_0^n`, is a bounded cochain of `A_0` with coboundary `P c_0 = c_0`. This is a contradiction. ∎

The lemma applies in two cases.
- *Amalgams:* `A_{i+1} = A_i *_C B` with `C` amenable. In the Bass--Serre tree the edges at the vertex `A_i` have as stabilizers the conjugates of `C` in `A_i`.
- *HNN extensions:* `A_{i+1} = <A_i, t | tct^{-1} = θ(c), c in C>` with `C` amenable. The edges at the vertex `A_i` have as stabilizers the conjugates of `C` and of `θ(C)` in `A_i`.

## Step 3. The free group is in the class

This is known (N. Monod and Y. Shalom; I. Mineyev, N. Monod and Y. Shalom for all non-elementary hyperbolic groups). Here is a short proof for the free group `A` on `a, b`.

Let `T` be the Cayley tree. For `x` in `A` let `I_x` be the path `x, xa, xab`. For `g, h` in `A` let `φ(g, h)` in `ℓ^2(A)` be the sum of the point functions `δ_x` over all `x` such that the geodesic from `g` to `h` runs through `I_x` in this direction, minus the sum of `δ_x` over all `x` such that it runs through `I_x` in the other direction. Then `φ` is equivariant, and `φ(h, g) = -φ(g, h)`. Put

`c(g_0, g_1, g_2) = φ(g_0, g_1) + φ(g_1, g_2) + φ(g_2, g_0)`.

The three geodesics form a tripod. A path `I_x` inside one leg contributes zero. The others have the centre of the tripod as their middle point, and each of the three geodesics contains at most one of them. So `|c| ≤ 3` (in fact `|c| ≤ 1`), and `c` is a bounded alternating cocycle.

Suppose `c = dβ` with a bounded cochain `β`. Then `z(g) = φ(1, g) - β(1, g)` is a 1-cocycle in the usual sense, `z(gh) = z(g) + g z(h)`, and `z(g) - q(g)` is bounded, where `q(g) = φ(1, g)`. We have `q(a^n) = 0` and `q(b^n) = 0`. So `z` is bounded on the group generated by `a` and on the group generated by `b`. A bounded cocycle in a Hilbert space is a coboundary (take the centre of a bounded orbit of the affine action). So after subtracting a coboundary from `z`, which changes `z` by a bounded amount, we have `z(a^n) = 0` and `z(b^n) = b^n ζ - ζ` for all `n`, with some `ζ` in `ℓ^2(A)`.

For positive integers `i_1, j_1, i_2, j_2, ...` let `w_k = a^{i_1} b^{j_1} ... a^{i_k} b^{j_k}`, `w_0 = 1`, and `u_k = w_{k-1} a^{i_k}`. Then `z(w_k) = z(w_{k-1}) + u_k (b^{j_k} ζ - ζ) = z(w_{k-1}) + w_k ζ - u_k ζ`. The word `w_n` contains the path `x, xa, xab` exactly for `x = u_k a^{-1}`, `k = 1, ..., n`, and never the reverse path. So

`q(w_n) - z(w_n) = Σ_{k=1}^{n} [ u_k (δ_{a^{-1}} + ζ) - w_k ζ ]`.

If a group element `g` goes to infinity in `A`, then `g ξ` tends weakly to 0 for every `ξ` in `ℓ^2(A)`. So we can choose `i_1, j_1, i_2, j_2, ...`, one after the other and once for all `n`, so large that each new vector in the sum is as orthogonal as we like to the sum of the vectors before it. Then

`|q(w_n) - z(w_n)|^2 ≥ n (|δ_{a^{-1}} + ζ|^2 + |ζ|^2) - 1 ≥ n/2 - 1`,

because `|δ_{a^{-1}} + ζ| + |ζ| ≥ 1`. So `q - z` is not bounded. This is a contradiction. Hence `H^2_b(A; ℓ^2(A)) ≠ 0`. ∎

## Step 4. Proof of Theorem 2

**(a)** (G. Higman, B. H. Neumann and H. Neumann.) Let `A_0` be the free group of rank 2. If `A_i` is countable and torsion-free, and `g`, `h` are non-trivial elements of it, let `A_{i+1} = <A_i, t | t g t^{-1} = h>`. This is an HNN extension with infinite cyclic edge groups, and it is again countable and torsion-free. Arrange the pairs `(g, h)` such that every pair of non-trivial elements of every `A_i` has its turn. In the union `G` all non-trivial elements are conjugate. By Step 3 and Lemma 2, `H^2_b(G; ℓ^2(G)) ≠ 0`.

`G` is simple, since a non-trivial normal subgroup contains a full conjugacy class. Let `G` act by isometries on a metric space `X`, and let `τ(g) = lim d(x, g^n x)/n` be the stable translation length. It does not depend on `x`, it is the same for conjugate elements, and `τ(g^2) = 2 τ(g)`. For `g ≠ 1` the elements `g` and `g^2` are non-trivial, so they are conjugate, and `τ(g) = 0`. If `X` is hyperbolic, a loxodromic element has `τ > 0`. So there is none.

**(b)** Let `A_0` be the free group of rank 2. Suppose that `A_i` is a countable torsion-free hyperbolic group. Let `g ≠ 1` be an element of it and `n ≥ 2`. In a torsion-free hyperbolic group every non-trivial element lies in a unique maximal cyclic subgroup, and this subgroup is malnormal. Let `h` generate the one that contains `g`, so `g = h^k`. Put `A_{i+1} = A_i *_{h = r^n} <r>`. It is torsion-free. It is hyperbolic by the combination theorem of M. Bestvina and M. Feighn, because the amalgamated cyclic group is malnormal in `A_i` (*A combination theorem for negatively curved groups*, J. Differential Geom. 35 (1992), with the addendum of 1996; see also Kharlampovich and Myasnikov, arXiv:math/9605205, Corollary 2). In it `(r^k)^n = g`. Arrange the pairs `(g, n)` such that each has its turn. In the union `G` every element has an `n`-th root for every `n`. By Step 3 and Lemma 2, `H^2_b(G; ℓ^2(G)) ≠ 0`. A finitely generated subgroup of `G` that is not cyclic lies in some `A_i`, and it is a non-elementary subgroup of a hyperbolic group. So it is acylindrically hyperbolic.

*`G` is the free `Q`-group of rank 2.* A `Q`-group is a group in which every element has exactly one `n`-th root for every `n ≥ 1`. In a torsion-free hyperbolic group an `n`-th root is unique if it exists. So `G` is a `Q`-group. Let `H` be a `Q`-group. Every homomorphism `ψ: A_i → H` extends to `A_{i+1}` in exactly one way: `r` must go to the `n`-th root of `ψ(h)`. So every homomorphism from the free group `A_0` to `H` extends to `G` in exactly one way. This is the universal property of the free `Q`-group.

**No group in (a) or (b) is acylindrically hyperbolic.** A non-elementary acylindrical action on a hyperbolic space has a loxodromic element `g` (D. Osin, arXiv:1304.1246, Theorem 1.1). In case (a) there is none. In case (b) we use that `g` lies in a maximal virtually cyclic subgroup `E(g)`, which contains all elements that commute with `g` (F. Dahmani, V. Guirardel and D. Osin, arXiv:1111.7048, Lemma 6.5 and Corollary 6.6; loxodromic elements of an acylindrical action satisfy the condition WPD needed there). Since `G` is torsion-free, `E(g)` is infinite cyclic. For every `n` there is an element `r_n` of `G` with `r_n^n = g`. It commutes with `g`, so it is in `E(g)`. But a non-trivial element of an infinite cyclic group does not have `n`-th roots in this group for all `n`. This is a contradiction. ∎
