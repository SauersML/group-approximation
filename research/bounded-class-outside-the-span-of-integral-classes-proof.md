---
rg: 2
id: bounded-class-outside-the-span-of-integral-classes-proof
kind: route
title: Wreath products with finite cyclic groups see only every m-th relator surface
target: bounded-class-outside-the-span-of-integral-classes
requires: []
---
Let S = ⟨b_1, b_2, b_3, b_4 | [b_1, b_2][b_3, b_4]⟩ be the fundamental group of the closed oriented surface of genus two, and [S] in H_2(S; ℤ) its fundamental class. We use homogeneous cochains: functions on G^{n+1} that are invariant under left multiplication by G.

**Fact.** There is a bounded homogeneous 2-cocycle Ω on S with real values and with value 1 on [S]. (Area of straight triangles in the hyperbolic plane, divided by the area of the surface; Gromov, Thurston.)

**The surfaces in G.** For i ≥ 1 there is a homomorphism σ_i : S → G with

b_1 ↦ tⁱa_1t⁻ⁱ, b_2 ↦ a_2, b_3 ↦ tⁱa_3t⁻ⁱ, b_4 ↦ a_4,

because r_i = 1 in G. Let c_i = σ_{i*}[S] in H_2(G; ℤ). An integral class has an integer value on every c_i.

**The wreath products.** Let m ≥ 1 and W_m = S^{ℤ/m} ⋊ ⟨τ⟩, where τ has order m and τ moves the entry at place j to place j + 1. For b in S let b@j be the element of S^{ℤ/m} with entry b at place j and 1 elsewhere. Then τⁱ(b@0)τ⁻ⁱ = b@i. We define φ_m : G → W_m by a_k ↦ b_k@0 and t ↦ τ. This is a homomorphism. Indeed r_i goes to

[b_1@i, b_2@0] · [b_3@i, b_4@0].

If m does not divide i, then the places i and 0 are different and both commutators are 1. If m divides i, we get ([b_1, b_2][b_3, b_4])@0 = 1.

**A bounded class on W_m.** Every element of W_m is uniquely xτ^k with x in S^{ℤ/m}. Let pr_j(xτ^k) = x_j be the entry of x at place j. Define

B_m(w_0, w_1, w_2) = Σ_{j ∈ ℤ/m} Ω(pr_j(w_0), pr_j(w_1), pr_j(w_2)).

Each summand satisfies the cocycle identity and is bounded, so B_m does and is, with sup |B_m| ≤ m · sup |Ω|. It is invariant: for u = yτ^l we have pr_j(uw) = y_j · pr_{j−l}(w). So the summand for j at the point (uw_0, uw_1, uw_2) is the summand for j − l at (w_0, w_1, w_2), since Ω is invariant under y_j.

**Its values.** Let β_m = φ_m^*[B_m] in H²(G; ℝ). It is bounded. We compute ⟨β_m, c_i⟩ = ⟨[B_m], (φ_mσ_i)_*[S]⟩. The homomorphism φ_mσ_i goes from S to S^{ℤ/m} and maps

b_1 ↦ b_1@i, b_2 ↦ b_2@0, b_3 ↦ b_3@i, b_4 ↦ b_4@0.

On S^{ℤ/m} the maps pr_j are homomorphisms. So ⟨β_m, c_i⟩ is the sum over j of the values of [Ω] on (pr_jφ_mσ_i)_*[S].

- *If m divides i,* then pr_0φ_mσ_i is the identity of S, and for j ≠ 0 the map is trivial. The value is 1.
- *If m does not divide i,* then for j = 0 the map sends b_1 and b_3 to 1, and b_2 and b_4 to themselves. It factors through the free group on two letters x_2, x_4, because b_1, b_3 ↦ 1, b_2 ↦ x_2, b_4 ↦ x_4 respects the relation of S. The second homology of a free group is 0, so the summand is 0. For j = i the same argument works with b_1 and b_3 in place of b_2 and b_4. For the other j the map is trivial. The value is 0.

**The class α.** We choose real numbers ε_1, ε_2, … with 0 < ε_m < 2^{−m}/m such that the numbers

α_i = Σ_{m | i} ε_m, i = 1, 2, 3, …

are linearly independent over ℚ. This is possible one after the other: α_i is ε_i plus a number that depends only on ε_1, …, ε_{i−1}, and α_i has to avoid the ℚ-linear span of α_1, …, α_{i−1}, a countable set. The sum A = Σ_m ε_m · (B_m ∘ φ_m) converges uniformly on G³, since |ε_m B_m| ≤ 2^{−m} sup |Ω|. So A is a bounded invariant cocycle. Let α be its class. A cycle that represents c_i is a finite sum of simplices, so we may evaluate term by term, and ⟨α, c_i⟩ = Σ_{m | i} ε_m = α_i.

**α is not in the span.** Suppose α = λ_1ι_1 + … + λ_kι_k with real λ_j and integral ι_j. Then every α_i = Σ_j λ_j⟨ι_j, c_i⟩ lies in the ℚ-vector space spanned by λ_1, …, λ_k. Its dimension is at most k. But α_1, …, α_{k+1} are linearly independent over ℚ, a contradiction. This proves part 1. ∎

**Part 2.** *n ≥ 4, finitely generated.* Let M be a closed oriented hyperbolic manifold of dimension n − 2 ≥ 2, and Λ its fundamental group. There is a bounded real class μ of degree n − 2 on Λ with value 1 on [M] (Gromov, Thurston). The cross product α × μ is a bounded class on G × Λ, and its value on c_i × [M] is α_i up to a sign that does not depend on i. These are integral homology classes, so the last argument applies.

*n ≥ 2, countable.* Let Γ be the fundamental group of a closed oriented hyperbolic manifold M of dimension n, and let Ω be a bounded invariant n-cocycle on Γ with value 1 on [M]. Let P be the free product of groups Γ_1, Γ_2, …, all isomorphic to Γ, and let ρ_i : P → Γ_i be the projection that is trivial on the other factors. Let ε_i in (0, 2^{−i}) be linearly independent over ℚ. Then Σ_i ε_i · (Ω ∘ ρ_i) is a bounded cocycle, and its value on the image of [M] in the homology of Γ_i ⊂ P is ε_i. The last argument applies again. ∎
