---
rg: 2
id: two-translates-three-disjoint-iff-free-subgroup-proof
kind: route
title: Greedy sets, an invariant measure on the subshift, and ping-pong between A and its complement
target: two-translates-three-disjoint-iff-free-subgroup
requires: []
---

Notation as in the claim. Translates Ad and Ad' are called disjoint only for d ≠ d'.

**Item 1.** By Zorn's lemma there is a maximal set A with a⁻¹b ∉ F for all distinct a, b ∈ A. If g ∉ A, then by maximality some a ∈ A has a⁻¹g ∈ F or g⁻¹a ∈ F, so g ∈ a(F ∪ F⁻¹). Hence AK = Γ for K = {1} ∪ F ∪ F⁻¹, which has at most 2n+1 elements.

*Best possible.* Let Γ = ℤ/(2n+1) × ℤ and F = {1, …, n} × {0}. Every nonzero element of ℤ/(2n+1) is one of ±1, …, ±n. So a set A as in item 1 has at most one point in each coset of ℤ/(2n+1) × {0}. Such cosets have 2n+1 points, so |A ∩ (ℤ/(2n+1) × [−m, m])| ≤ 2m+1. If AK = Γ, counting in ℤ/(2n+1) × [−m, m] for m → ∞ gives |K| ≥ 2n+1.

*Two can be enough.* Let Γ be free on infinitely many generators, F a set of n of them, and A the set of elements of even length. If a, b ∈ A, then a⁻¹b has even length, so it is not in F. For a generator s we have A ∪ As = Γ.

**Item 2.** Let Γ be countable and amenable, and let m be a finitely additive probability measure on all subsets of Γ, invariant under right translations. If n translates of A are pairwise disjoint, then n·m(A) ≤ 1. If k translates cover, then k·m(A) ≥ 1. So n ≤ k.

If D is a tile, with Γ the disjoint union of the sets tD (t ∈ T), put A = T and K = D. The translates Td, d ∈ D, are pairwise disjoint and TD = Γ.

Conversely let A, K be as stated with |K| = |D|. The set X = X(D,K) of all such A, for these fixed D and K, is compact, nonempty and invariant under A ↦ gA. As Γ is amenable, X carries an invariant Borel probability measure μ. Put δ = μ{A : 1 ∈ A}. By invariance μ{A : g ∈ A} = δ for every g. The events 1 ∈ Ad, d ∈ D, are pairwise disjoint and each has measure δ, so |D|δ ≤ 1. The events 1 ∈ Ak, k ∈ K, cover X, so |K|δ ≥ 1. Hence δ = 1/|D|, and 1 ∈ AD for almost every A. By invariance g ∈ AD for almost every A, for each g. As Γ is countable, AD = Γ for almost every A, and AD is the disjoint union of the translates Ad. If ad = a'd' then d = d' because the translates are disjoint, and so a = a'. Therefore the sets aD, a ∈ A, are pairwise disjoint, and D is a tile.

**Item 3, (b) ⇒ (a)** is clear.

**(c) ⇒ (b).** Let F₂ ≤ Γ be free on a, b, and let A₀ be the set of reduced words that end with the letter a. The words in A₀bⁱ (i ≥ 0) end with a followed by exactly i letters b, so these translates are pairwise disjoint. If w ∈ F₂ does not end with a⁻¹, then wa ∈ A₀, so w ∈ A₀a⁻¹. If w ends with a⁻¹, then wb⁻¹ is reduced and ends with b⁻¹, so wb⁻¹ ∈ A₀a⁻¹ and w ∈ A₀a⁻¹b. So two translates of A₀ cover F₂. Let R be a set of representatives of the left cosets gF₂, so that Γ is the disjoint union of the sets rF₂. Then A = RA₀ has the same properties in Γ. One translate of A does not cover, since that would mean A = Γ. So cov(A) = 2.

**(a) ⇒ (c).** We give a direct proof with explicit generators; a shorter one from the Jónsson–Dekker theorem is at the end. Let Ak₁ ∪ Ak₂ = Γ, and let Ad (d ∈ D₀) be pairwise disjoint, |D₀| = 3. Replace A by Ak₁ and D₀ by k₁⁻¹D₀. Then, with g = k₁⁻¹k₂,

  A ∪ Ag = Γ.

Let B = Γ∖A. Then B ⊆ Ag, so Bg⁻¹ ⊆ A. Multiplying the displayed equation by g⁻¹ gives Ag⁻¹ ∪ A = Γ, so B ⊆ Ag⁻¹ and Bg ⊆ A. Together:

  (1) Bg ⊆ A and Bg⁻¹ ⊆ A.

If Ad and Ad' are disjoint, then Ad(d')⁻¹ is disjoint from A:

  (2) A·d(d')⁻¹ ⊆ B for distinct d, d' in a set D whose translates Ad are pairwise disjoint.

*From three to four.* Let D₀ = {d₁, d₂, d₃} and z_i = d_i d₃⁻¹ g for i = 1, 2. By (2) and (1), Az_i ⊆ Bg ⊆ A. The sets Az₁ and Az₂ are disjoint, because Ad₁ and Ad₂ are. So the six sets Az_i d_j (i = 1, 2; j = 1, 2, 3) are pairwise disjoint: for different j they lie in different sets Ad_j, and for the same j they are translates of Az₁ and Az₂ by one element. In the same way every family of m pairwise disjoint translates Ae gives the family of 2m pairwise disjoint translates Az_i e. So pack(A) = ∞, which is the last sentence of item 3. As A is not empty, the six elements z_i d_j are distinct. So we may choose a set D = {e₁, e₂, e₃, e₄} of four elements with pairwise disjoint translates Ae_i.

*Ping-pong.* Put s = e₁⁻¹ g e₂ and t = e₃⁻¹ g e₄. Each of the letters s, s⁻¹, t, t⁻¹ has the form e_i⁻¹ g^{±1} e_j:

| letter | i (first) | j (last) |
|---|---|---|
| s | 1 | 2 |
| s⁻¹ | 2 | 1 |
| t | 3 | 4 |
| t⁻¹ | 4 | 3 |

The last index of a letter l equals the first index of a letter l' exactly when l' = l⁻¹. So a nonempty reduced word w in s, t is, as an element of Γ,

  w = e_i⁻¹ · g^{±1} p₁ g^{±1} p₂ … g^{±1} · e_j,

where i is the first index of its first letter, j the last index of its last letter, and every p is of the form e_u e_v⁻¹ with u ≠ v. By (1) and (2), right multiplication by e_i w e_j⁻¹ maps B into A.

Suppose w = 1 in Γ for some nonempty reduced word w. Choose a letter l that is neither the inverse of the first letter of w nor the last letter of w. Then l w l⁻¹ is reduced, and it is also trivial in Γ. The first index of l equals the last index of l⁻¹. So e_i (l w l⁻¹) e_i⁻¹ = 1 maps B into A, that is B ⊆ A, and B is empty. But by (2) B contains a translate of the nonempty set A, a contradiction. So s and t generate a free group of rank 2.

**Item 4.** If Γ contains a free group of rank 2, take A as in (b), with Γ = Ak₁ ∪ Ak₂. Then Γ = A ∪ Ak₂k₁⁻¹, so B = Γ∖A lies in a translate of A, and pack(B) = ∞ too. Conversely let Γ = A ⊔ B, let Ad₁, Ad₂, Ad₃ be pairwise disjoint, and let Be₁, Be₂, Be₃ be pairwise disjoint. Then Ad₁d₃⁻¹ and Ad₂d₃⁻¹ are disjoint from each other and from A, so they are disjoint subsets of B. In the same way Be₁e₃⁻¹ and Be₂e₃⁻¹ are disjoint subsets of A. So these four sets are pairwise disjoint, and Γ is the union of A and B in two ways: from the first and the third set, and from the second and the fourth. This is a paradoxical decomposition with four pieces. (They need not fill Γ; this does not change the Tarski number, see Ershov, Golan and Sapir, [arXiv:1401.2202](https://arxiv.org/abs/1401.2202), Theorem A.1.) By the Jónsson–Dekker theorem Γ contains a free group of rank 2.

*Item 4 gives (a) ⇒ (c) again.* In the situation of (1) and (2), with |D| ≥ 3, the sets Ad₁d₃⁻¹ and Ad₂d₃⁻¹ are disjoint subsets of B, and as Bg⁻¹ ⊆ A, the sets Bg⁻¹d₁d₃⁻¹g and Bg⁻¹d₂d₃⁻¹g are disjoint subsets of Bg ⊆ A. This is again a paradoxical decomposition with four pieces. ∎
