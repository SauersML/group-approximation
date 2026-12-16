---
rg: 2
id: positive-l2-betti-gives-one-set-paradox-proof
kind: route
title: Send every element to a nearby coset of a cyclic group with bounded crowding, then let one point of the coset serve the whole crowd by a digit trick
target: positive-l2-betti-gives-one-set-paradox
requires:
  - two-translates-three-disjoint-iff-free-subgroup
  - torsion-groups-have-every-first-l2-betti-number
---

Notation as in the claim. We put 1/∞ = 0.

## Step 1. A digit trick

Let N, r ≥ 1, and let W be the set of integers w with 0 ≤ w < N^r for which at least one of the r digits in base N is 0. Then |W| = N^r − (N−1)^r ≤ r·N^(r−1).

**Lemma 1.** For all integers p₁, …, p_r there is an integer a with 0 ≤ a < N^r such that the residue of p_j − a modulo N^r lies in W, for every j.

*Proof.* We choose the digits a₀, a₁, …, a_{r−1} of a one after the other. Let a₀, …, a_{j−2} be chosen, and let c be the residue of p_j − (a₀ + a₁N + … + a_{j−2}N^(j−2)) modulo N^j. Let a_{j−1} be the integer part of c/N^(j−1). Then p_j − a is congruent modulo N^j to a number in [0, N^(j−1)), whatever the later digits are. So the digit of p_j − a at the place N^(j−1) is 0. ∎

## Step 2. The criterion (item 1)

Let H = ⟨x⟩, Y, k, r be as in item 1. Join g ∈ G to the cosets gyH, y ∈ Y. Every g has at least one and at most k neighbours, and a finite set E ⊂ G has at least |E|/r neighbours. Replace every coset by r copies of itself. By Hall's theorem for families of finite sets (M. Hall's version for infinite families) there is an injective choice. So there is a map g ↦ y(g) ∈ Y such that every coset C ∈ G/H is equal to g·y(g)H for at most r elements g.

*Case q = ∞.* Let N ≥ 1. In every coset C fix a base point c, so C = {c·x^p : p ∈ ℤ}. Let g₁, …, g_s (s ≤ r) be the elements sent to C, and g_j·y(g_j) = c·x^(p_j). Take a from Lemma 1 for p₁, …, p_s (repeat one of them if s < r; take a = 0 if s = 0), and let A ∩ C = {c·x^(a+mN^r) : m ∈ ℤ}. Then p_j = a + mN^r + w with m ∈ ℤ and w ∈ W, so g_j ∈ A·x^w·y(g_j)⁻¹. So AK = G for K = {x^w y⁻¹ : w ∈ W, y ∈ Y}, and |K| ≤ k·r·N^(r−1). The translates A·x^i, 0 ≤ i < N^r, are pairwise disjoint.

*Case q finite.* Let N be the least integer with N^r ≥ q. Proceed in the same way with 0 ≤ p_j < q, but let A ∩ C be the single point c·x^a. As −N^r < p_j − a < N^r, the number p_j − a lies in W or in W − N^r. So AK = G for K = {x^w y⁻¹ : w ∈ W ∪ (W − N^r), y ∈ Y}. We have N ≤ 2q^(1/r), hence |K| ≤ 2k·r·N^(r−1) ≤ k·r·2^r·q^(1−1/r). As A has one point in each coset of H, the translates Ah, h ∈ H, are pairwise disjoint.

*Case r = 1.* Now at most one g is sent to each coset C. Let A ∩ C be the point g·y(g), or any point if there is no such g. Then g ∈ A·y(g)⁻¹, so AY⁻¹ = G, and the translates Ah, h ∈ H, are pairwise disjoint. ∎

If AK = G for a finite set K, then cov(A) ≤ |K|; this gives item 1.

## Step 2b. Making the packing number finite (items 2 and 3)

Let A, D, K be as in item 2. We use several times: Ad ∩ Ad' is not empty if and only if a⁻¹a' = d(d')⁻¹ for some a, a' ∈ A. The set DD⁻¹ is finite, symmetric and contains 1. Choose z₀, z₁ ∈ G with z₀z₁⁻¹ ∉ K⁻¹(DD⁻¹)²K, and put K' = Kz₀ ∪ Kz₁, so |K'| ≤ 2|K|.

List the elements of G∖DD⁻¹ as g₁, g₂, … (if G is not countable, use the least ordinal of the size of G). As finitely many translates of A cover G, the set A has the same cardinality as G. So we can choose a₁, a₂, … ∈ A one after the other such that, with t_n = a_n g_n, the sets {a_n, t_n}DD⁻¹K' are pairwise disjoint: at each step the earlier choices exclude only finitely many elements (if G is not countable, fewer than |G|). Let R_n = A ∩ t_nDD⁻¹ and

  A' = (A ∖ ⋃ R_n) ∪ {t_n : n}.

*The translates A'd, d ∈ D, are pairwise disjoint.* We have to show that a⁻¹a' ∉ DD⁻¹ for distinct a, a' ∈ A'. As DD⁻¹ is symmetric, there are three cases. For a, a' ∈ A this is the hypothesis on A. If a = t_n and a' ∈ A lies in no R_m, then a' ∉ t_nDD⁻¹ by the definition of R_n. If a = t_n and a' = t_m with n ≠ m, then t_m ∈ t_nDD⁻¹ would give a common point of the sets with the numbers n and m. So pack(A') ≥ |D|.

*pack(A') ≤ |DD⁻¹|.* No a_n is removed: a_n ∈ t_nDD⁻¹ would give g_n = a_n⁻¹t_n ∈ DD⁻¹, and a_n ∈ t_mDD⁻¹ with m ≠ n would give a common point of the sets with the numbers n and m. So a_n and t_n are both in A', and every element outside DD⁻¹ is of the form a⁻¹a' with a, a' ∈ A'. Now let the translates A'e, e ∈ E, be pairwise disjoint. Then e(e')⁻¹ is never of this form for distinct e, e' ∈ E, so

  (E) EE⁻¹ ⊆ DD⁻¹.

Hence E ⊆ DD⁻¹e' for a fixed e' ∈ E, and |E| ≤ |DD⁻¹|.

*A'K' = G.* Let p ∈ G. As AK = G, we can write p = a·k·z₀ = a'·k'·z₁ with a, a' ∈ A and k, k' ∈ K. If a ∈ R_n and a' ∈ R_m, then p lies in t_nDD⁻¹K' and in t_mDD⁻¹K', so n = m. So if both a and a' were removed, they would lie in one set t_nDD⁻¹. Then a⁻¹a' ∈ (DD⁻¹)², and z₀z₁⁻¹ = k⁻¹a⁻¹a'k' ∈ K⁻¹(DD⁻¹)²K, against the choice of z₀ and z₁. So one of a, a' is in A', and p ∈ A'K'. Hence cov(A') ≤ 2|K|.

*The last sentence of item 2.* Let cov(A) < pack(A). If pack(A) is finite, there is nothing to show. If pack(A) = ∞, then cov(A) is still finite; take D with 2cov(A) + 1 elements and pairwise disjoint translates Ad, and K with |K| = cov(A). Then cov(A') ≤ 2cov(A) < |D| ≤ pack(A') < ∞. This proves item 2.

This form of the step, without any further hypothesis on A, was found by the referee ga-actions-ref-20.

**Addition.** Let D = {hⁱ : 0 ≤ i < n} for an element h of infinite order, or let D be a finite subgroup with n elements. Then pack(A') = n. For by (E), Ee'⁻¹ consists of powers hʲ whose exponents differ by less than n, or lies in the subgroup D; so |E| ≤ n.

**Item 3.** Let F₂ ≤ G be free on a, b, and A = RA₀ as in the proof of `two-translates-three-disjoint-iff-free-subgroup`: A₀ is the set of reduced words that end with a, and R a set of representatives of the left cosets of F₂. Then AK = G with |K| = 2, and the translates Abⁱ, i ≥ 0, are pairwise disjoint. Item 2 and the addition, for D = {bⁱ : 0 ≤ i < n}, give cov(A') ≤ 4 and pack(A') = n.

## Step 3. The counting inequality

Let G be infinite, let x, y₁, …, y_{k−1} be a family of elements that generates G, let H = ⟨x⟩ have order q ≤ ∞, y₀ = 1 and Y = {y₀, …, y_{k−1}}.

**Lemma 2.** |EYH/H| > (β(G) + 1/q)·|E| for every nonempty finite E ⊂ G.

*Proof.* Let 𝓒 be the Cayley graph with edges from g to gx and from g to gy_i (1 ≤ i ≤ k−1), for all g ∈ G. Its ℓ²-chains of degree 1 form ℓ²(G)^k. Let Z_𝓒 be the closed subspace spanned by the finite cycles. As G is infinite, the kernel of the boundary map ℓ²(G)^k → ℓ²(G) has dimension k − 1 over G, and

  (3) β(G) = k − 1 − dim_G Z_𝓒.

This is the usual computation of β(G) from the presentation complex for these generators and all relations of G; it may have infinitely many 2-cells. In the universal cover the boundaries of the 2-cells span all finite cycles of 𝓒, and a submodule of ℓ²(G)^k has the same dimension as its closure (Lück, *L²-Invariants*, Springer 2002, Chapter 6).

Let 𝓑 be the bipartite graph with vertex set G ⊔ G/H and one edge e(g, i) from g to gy_iH for every g ∈ G and 0 ≤ i ≤ k−1. G acts on it from the left, freely on the edges, and its ℓ²-chains of degree 1 also form ℓ²(G)^k. Let Z be the closed span of its finite cycles. Orient the edges from G to G/H. Define a bounded G-map T from the 1-chains of 𝓒 to those of 𝓑 by

  (g, gx) ↦ e(g, 0) − e(gx, 0),  (g, gy_i) ↦ e(g, i) − e(gy_i, 0).

These are the paths g → gH → gx and g → gy_iH → gy_i, so T maps cycles to cycles. Every finite cycle of 𝓑 is hit: the path from g over gy_iH = g'y_jH to g' in 𝓑 is the image of the path in 𝓒 from g to gy_i, then along edges of type x to g'y_j, then to g'. (For i = 0 or j = 0 the first or last part is empty.) So T(Z_𝓒) is dense in Z. If q is finite, T kills the cycles g → gx → … → gx^q = g. Their closed span is isomorphic to ℓ²(G/H), of dimension 1/q. Hence

  dim_G Z ≤ dim_G Z_𝓒 − 1/q = k − 1 − β(G) − 1/q,

also for q = ∞. Let P be the projection of ℓ²(G)^k onto the orthogonal complement of Z. Then

  (4) Σ_i ⟨P e(g, i), e(g, i)⟩ = dim_G Z^⊥ ≥ 1 + β(G) + 1/q for every g ∈ G.

Let F be the finite set of the k|E| edges of 𝓑 at the points of E, and 1_F the projection onto ℓ²(F). The operator 1_F P 1_F is positive of norm at most 1, so its trace is at most its rank. Its rank is at most dim P(ℓ²(F)) = |F| − dim(ℓ²(F) ∩ Z). The space ℓ²(F) ∩ Z contains all cycles in F, and these form a space of dimension |F| − |V| + c, where V = E ⊔ EYH/H is the set of vertices of F and c ≥ 1 the number of components. So the trace is at most |V| − c < |E| + |EYH/H|. By (4) the trace is at least (1 + β(G) + 1/q)|E|. ∎

## Step 4. Items 4 to 6

**Item 4.** Let S be a finite generating set of G with d elements, and Y = {1} ∪ S. Let k = d + 1, so |Y| ≤ k, and let r be an integer with r ≥ 1/β(G). For every x ∈ G, Lemma 2 applies to the family consisting of x and the elements of S, and gives |EYH/H| ≥ |E|/r with H = ⟨x⟩. The numbers k and r do not depend on x. We use the sets A of Step 2 and make the packing number finite with item 2.

If x has infinite order, let D = {x^i : 0 ≤ i < N^r}. By the addition in Step 2b there is A' with pack(A') = N^r and cov(A') ≤ 2k·r·N^(r−1). The quotient is at least N/(2kr), for every N.

If x has finite order q, let D = H. Then there is A' with pack(A') = q and cov(A') ≤ 2k·r·2^r·q^(1−1/r). The quotient is at least q^(1/r)/(2k·r·2^r), and q can be taken arbitrarily large.

*Residually finite groups.* If a residually finite G as in item 4 has no element of infinite order, it is an infinite finitely generated residually finite torsion group. By Zelmanov's solution of the restricted Burnside problem, with the reduction of Hall and Higman and the classification of finite simple groups, a finitely generated residually finite group of bounded exponent is finite. So the orders of the elements of G are unbounded.

**Item 5.** Apply Lemma 2 to x, y, z with Y = {1, y, z}. It gives |EYH/H| ≥ |E|. The case r = 1 in Step 2 gives the set A.

**Item 6.** We may assume n ≥ 3. By Osin (arXiv:0812.2093, Theorem 2.3), or by `torsion-groups-have-every-first-l2-betti-number`, there is a torsion group G generated by three elements x, y, z with β(G) ≥ 2 − 1/n. Let q be the order of x. In the proof of Lemma 2 we have dim_G Z ≥ 0 and k = 3, so β(G) ≤ 2 − 1/q and q ≥ n. As β(G) ≥ 1, item 5 gives A with cov(A) ≤ 3 and pack(A) ≥ q ≥ n. If cov(A) ≤ 2, then cov(A) = 2, since cov(A) = 1 means A = G and pack(A) = 1. By item 3 of `two-translates-three-disjoint-iff-free-subgroup`, G would contain a free group, which is false for a torsion group. The same argument proves the last sentence of item 6. For A' apply item 2 and the addition with D = ⟨x⟩: we get cov(A') ≤ 6 and pack(A') = q ≥ n. ∎

**Remark on Tarski numbers.** Let AK = G with |K| = 3 and let Ad₁, …, Ad₆ be pairwise disjoint. Write G as a disjoint union of sets P_i k_i with P_i ⊆ A, i = 1, 2, 3. The six sets P_i d_i and P_i d_{i+3} are pairwise disjoint, and each of the two triples can be moved piece by piece onto G. So the Tarski number of G is at most 6.
