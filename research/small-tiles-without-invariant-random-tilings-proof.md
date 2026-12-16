---
rg: 2
id: small-tiles-without-invariant-random-tilings-proof
kind: route
title: Ten consecutive points contain at most one centre, but three added elements are enough in a free Burnside group, and tiles lift from quotients
target: small-tiles-without-invariant-random-tilings
requires: [free-burnside-groups-are-monotileable]
---
**Lemma 1.** Let C be an invariant random tiling of G by T. Then P(g ∈ C) = 1/|T| for every g in G.

*Proof.* By invariance p = P(g ∈ C) does not depend on g. The element 1 lies in cT for exactly one c in C. So exactly one of the elements t^{−1}, t in T, is in C. Hence 1 = Σ_{t ∈ T} P(t^{−1} ∈ C) = p|T|. ∎

**Lemma 2.** Let w ≥ 1, let R be a finite set of integers whose differences contain 1, 2, …, w − 1, and let a in G have order at least w, or infinite order. If T is a tile that contains a^i for all i in R and has an invariant random tiling, then |T| ≥ w.

*Proof.* Let C be any tiling by T, g in G, and suppose that ga^s and ga^t are in C with 0 ≤ s < t ≤ w − 1. They are different, by the assumption on the order. Choose i, j in R with i − j = t − s. Then ga^s · a^i = ga^t · a^j. This element lies in ga^sT and in ga^tT, a contradiction. So at most one of the w different elements g, ga, …, ga^{w−1} is in C. If C is an invariant random tiling, we take the expected number of these elements in C. By Lemma 1, w/|T| ≤ 1. ∎

**Part 1.** The set R = {0, 1, 2, 6, 9} has the differences 1 = 1 − 0, 2 = 2 − 0, 3 = 9 − 6, 4 = 6 − 2, 5 = 6 − 1, 6 = 6 − 0, 7 = 9 − 2, 8 = 9 − 1, 9 = 9 − 0. So Lemma 2 applies with w = 10. If G is amenable, every tile has an invariant random tiling: the set of all tilings by T is a nonempty compact subset of {0, 1}^G, and G acts on it by homeomorphisms.

**Part 2.** Let n_0 ≥ 10 be at least the number of `free-burnside-groups-are-monotileable`, let n ≥ n_0 be odd, and let B = B(2, n) with free generators a, b. The element a has order n: B maps onto ℤ/n with a ↦ 1 and b ↦ 0.

*The tile in B.* By `free-burnside-groups-are-monotileable`, for every finite F ⊂ B there are elements z_1, z_2, z_3 of B such that F ∪ {z_1, z_2, z_3} is a tile of B. Take F = {1, a, a², a⁶, a⁹}. We get a tile T of B with at most 8 elements. Let C be a tiling of B by T.

*Lift to H.* Let π : H → B be onto. Choose ã in H with π(ã) = a, and let T̃ ⊂ H consist of ã^i for i in {0, 1, 2, 6, 9} and of one preimage of every other element of T. Then π maps T̃ bijectively onto T. Let C̃ = π^{−1}(C). For h in H there is exactly one pair (c, t) in C × T with π(h) = ct. Let t̃ be the element of T̃ over t. Then h = (h t̃^{−1}) t̃ with h t̃^{−1} in C̃. If h = c̃′t̃′ with c̃′ in C̃ and t̃′ in T̃, then π(c̃′) = c and π(t̃′) = t, so t̃′ = t̃ and c̃′ = h t̃^{−1}. So C̃ is a tiling of H by T̃.

*From H to G.* G is a disjoint union of left cosets gH, and each of them is a disjoint union of the sets gc̃T̃, c̃ in C̃. So T̃ is a tile of G. The order of ã is infinite or a multiple of n, so at least 10. By part 1 T̃ has no invariant random tiling. ∎

**Part 3.** Let r ≥ 1 and R_r = {0, 1, …, r − 1} ∪ {r, 2r, …, r²}. It has 2r elements, and its differences contain 1, 2, …, r²: every such number is jr − i with 1 ≤ j ≤ r and 0 ≤ i ≤ r − 1. Choose r with r² + 1 > 2r + k, and an element a of G of order at least r² + 1 or of infinite order. The set F = {a^i : i ∈ R_r} has at most 2r elements. By assumption it lies in a tile T with at most 2r + k < r² + 1 elements. By Lemma 2 with w = r² + 1, T has no invariant random tiling. So G is not amenable. ∎

**Part 4.** We show more: *let N be an amenable normal subgroup of G, let w and R be as in Lemma 2, and let a in N have order at least w or infinite order. Then every tile T of G that contains a^i for all i in R has at least w elements.* With R = {0, 1, 2, 6, 9} and w = 10 this is the first sentence. The second one follows with the sets R_r of part 3: if k is given, choose r with r² + 1 > 2r + k and a in N of order at least r² + 1.

Let C be a tiling of G by T. For t in T let E_t = {x ∈ N : xt^{−1} ∈ C}. Every x in N can be written as x = ct with c in C and t in T in exactly one way: c is unique because the sets cT are disjoint, and then t = c^{−1}x. So N is the disjoint union of the sets E_t (some of them may be empty). Fix t and let b = t^{−1}at; it lies in N. For x in N and 0 ≤ s < w we have xb^s t^{−1} = (xt^{−1})a^s. By the proof of Lemma 2, which works for every tiling, at most one of the elements (xt^{−1})a^s, 0 ≤ s < w, is in C. So for every x at most one of the elements xb^s is in E_t. So the w sets E_t b^{−s}, 0 ≤ s < w, are disjoint: if y were in E_t b^{−s} and in E_t b^{−s′} with s ≠ s′, then y is in N and both yb^s and yb^{s′} would be in E_t. They are subsets of N, because b is in N. Let μ be a finitely additive probability measure on N that is invariant under right multiplication. Then wμ(E_t) ≤ 1. Summing over t we get 1 = Σ_t μ(E_t) ≤ |T|/w. ∎

**On the examples in the statement.** *Free subgroups.* The free group of rank two maps onto B(2, n), so every group that contains it is covered. *Free Burnside groups.* B(m, n) with m ≥ 2 maps onto B(2, n). It is a torsion group, so it has no nonabelian free subgroup. *Adian's groups.* Let A = A(m, n), with infinite cyclic center Z and A/Z = B(m, n). If E ⊂ A were a free group of rank two, then E ∩ Z would be central in E, so trivial, and E would embed in the torsion group B(m, n), a contradiction. That A has no elements of finite order except 1 is a theorem of Adian.
