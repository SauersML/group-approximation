---
rg: 2
id: hyperbolic-groups-have-peelable-tiles-proof
kind: route
title: Three long elements in general position, and a random walk away from the identity that ends in free elements
target: hyperbolic-groups-have-peelable-tiles
requires: [peelable-tiles-survive-random-sections]
---
Fix a finite generating set of H and δ ≥ 1 such that (p|r)_o ≥ min{(p|q)_o, (q|r)_o} − δ for all points, where (p|q)_o = ½(d(o, p) + d(o, q) − d(p, q)). We write |h| = d(1, h). Two rules are used all the time: (a|ab)_1 = |a| − (a⁻¹|b)_1, and (y|p)_x = d(x, y) − (x|p)_y. We may assume that 1 lies in F: when F gets larger, the sets Q_i get larger, so a pair (F, Z) stays κ-peelable when F is replaced by a subset.

## Choice of the elements

For an element u of infinite order let E(u) be the maximal virtually cyclic subgroup that contains it; it is the stabilizer of the pair {u⁺, u⁻} of its limit points in ∂H, and also the stabilizer of the set of limit points of any power. If two elements of infinite order have a common limit point, they have the same pair of limit points. Since H has no nontrivial finite normal subgroup, there is u with E(u) = ⟨u⟩ (Arzhantseva, Minasyan and Osin, [arXiv math/0601590](https://arxiv.org/abs/math/0601590), Lemma 3.8). Then the stabilizer of u⁺ is ⟨u⟩, and no element of H maps u⁺ to u⁻.

Let S = FF⁻¹. We choose g_1, g_2, g_3 in H, one after the other, such that g_i⁻¹sg_i ∉ ⟨u⟩ for 1 ≠ s in S, and g_j ∉ Sg_i⟨u⟩ for i < j. This is possible: for given s there are at most finitely many powers uᵏ conjugate to s, and {g : g⁻¹sg = uᵏ} is empty or a coset of the centralizer of s; it matters only for s of infinite order, when this centralizer is virtually cyclic. (If s has finite order and s ≠ 1, then g⁻¹sg is never in ⟨u⟩.) And Sg_i⟨u⟩ is a finite union of cosets of virtually cyclic subgroups. By a theorem of B. H. Neumann, H is not a finite union of cosets of subgroups of infinite index.

Put ξ_{t,i} = t⁻¹g_iu⁺ for t in F, and ζ_i = g_iu⁻. *These points are pairwise distinct.* If t⁻¹g_iu⁺ = t'⁻¹g_ju⁺, then t't⁻¹g_i lies in g_j⟨u⟩. By the choice this gives i = j and then t = t'. If g_iu⁻ = g_ju⁻, then g_i⁻¹g_j lies in ⟨u⟩, so i = j. And a point ξ is never a point ζ.

Let z_i = g_iuⁿg_i⁻¹, where n will be large. All constants C, C', … below depend on H, F, u, g_1, g_2, g_3, but not on n. Put Z = {z_1, z_2, z_3}, T = F ∪ Z. For large n the three elements are distinct and not in F, and for n → ∞

- z_i⁻¹ → ζ_i, and z_i → g_iu⁺;
- t⁻¹z_i → ξ_{t,i} for t in F;
- z_l⁻¹z_i → ζ_l for l ≠ i, since (z_l⁻¹|z_l⁻¹z_i)_1 = |z_l| − (z_l|z_i)_1 and (z_l|z_i)_1 is bounded.

So there is C with (v|v')_1 ≤ C whenever v and v' are two of the listed elements t⁻¹z_i (t in T, t ≠ z_i) or z_i⁻¹ that belong to different limit points, for all large n. The same C can be used for (z_i|z_l)_1 with i ≠ l. We may also take C ≥ |t| for t in F.

**(I)** *There is C'' such that (z_i⁻¹|q)_1 ≥ M := min_j|z_j| − C'' for every i and every q ≠ 1 in Q_i.* Let q = ab with a = z_i⁻¹t, b = t'⁻¹z_j, where t, t' lie in T and t ≠ z_i. First, (z_i⁻¹|a)_1 = |z_i| − (z_i|t)_1 ≥ |z_i| − C, both for t in F and for t = z_l. If t' = z_j, then q = a. If t = t', then q = z_i⁻¹z_j with j ≠ i, and again (z_i⁻¹|q)_1 ≥ |z_i| − C. Otherwise t ≠ t' and t' ≠ z_j. Then a⁻¹ = t⁻¹z_i and b = t'⁻¹z_j are listed elements that belong to different limit points, because t ≠ t'. So (a|q)_1 = |a| − (a⁻¹|b)_1 ≥ |a| − C ≥ |z_i| − 2C, and (z_i⁻¹|q)_1 ≥ |z_i| − 2C − δ.

**(II)** (z_i⁻¹|z_l⁻¹)_1 ≤ C for i ≠ l. Hence for each p in H there is at most one i with (p|z_i⁻¹)_1 > C + δ.

Now fix n such that M > 10(C + δ). Let ℓ be the largest word length of an element of Q_1 ∪ Q_2 ∪ Q_3. Every q ≠ 1 in these sets has |q| ≥ M.

## Many free elements

Let B ⊂ H be finite and nonempty, let P be the set of elements of B that are not free in B, and E = B \ P. For x in P and i = 1, 2, 3 there is y_i(x) = xq in B with q ≠ 1 in Q_i; we fix one such element for each x and i. Call i *good* for x if (x⁻¹|z_i⁻¹)_1 ≤ C + δ. By (II) at least two indices are good for x; we choose two of them, once and for all.

Let i be good for x and y = y_i(x) = xq. Then

(1) (1|y)_x = (x⁻¹|q)_1 ≤ C_2 := C + 2δ,

because min{(x⁻¹|q)_1, (q|z_i⁻¹)_1} ≤ (x⁻¹|z_i⁻¹)_1 + δ ≤ C + 2δ, and (q|z_i⁻¹)_1 ≥ M is larger. So |y| = |x| + |q| − 2(1|y)_x > |x|.

Start at a point x of P. As long as the present point x' lies in P, choose one of its two good indices i, each with probability ½, and go to y_i(x'). As |x'| grows and B is finite, this ends at a random point of E. Let x = x_0, x_1, …, x_m = e, m ≥ 1, be a possible course that ends at e in E. Put C_3 = C_2 + δ.

(2) *For 0 ≤ r < m we have (1|e)_{x_r} ≤ C_3 and (x_{r+1}|e)_{x_r} ≥ M − C_3 − δ.* For r = m − 1 this follows from (1) and |q| ≥ M. Suppose that r + 1 < m and that it holds for r + 1. By (1), (1|x_r)_{x_{r+1}} = d(x_r, x_{r+1}) − (1|x_{r+1})_{x_r} ≥ M − C_2, and this is larger than C_3 + δ. As min{(1|x_r), (x_r|e)} ≤ (1|e) + δ ≤ C_3 + δ, all at x_{r+1}, we get (x_r|e)_{x_{r+1}} ≤ C_3 + δ. So (x_{r+1}|e)_{x_r} = d(x_r, x_{r+1}) − (x_r|e)_{x_{r+1}} ≥ M − C_3 − δ, which is larger than C_2 + δ. As min{(1|e), (e|x_{r+1})} ≤ (1|x_{r+1}) + δ ≤ C_2 + δ, all at x_r, we get (1|e)_{x_r} ≤ C_3.

(3) *Given x and e, there is at most one course from x to e.* If i is the index used at x_r, then (I) and (2) give (e|x_rz_i⁻¹)_{x_r} ≥ M − C_3 − 2δ > C + δ. By (II) this determines i from x_r and e.

So a walk from x ends at e with probability at most 2^{−m}, where m = m(x, e) ≥ 1 is the length of the course. How many x in P have m(x, e) = m for given e? By (2) such an x has (1|e)_x ≤ C_3, so it lies within a constant C_4, an integer, of a geodesic from 1 to e. And d(x, e) ≤ mℓ. So there are at most b(mℓ + C_4 + 1) such x, where b is the size of a ball of radius C_4 + 1. Therefore

|P| = Σ_{x∈P} Σ_{e∈E} Prob(x ends at e) ≤ |E| · Σ_{m≥1} 2^{−m} b(mℓ + C_4 + 1) = |E| · K, with K = b(2ℓ + C_4 + 1).

So |B| ≤ (1 + K)|E|, and (F, Z) is κ-peelable with κ = 1/(1 + K). ∎
