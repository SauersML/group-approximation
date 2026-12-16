---
rg: 2
id: simplicial-volumes-of-one-group-accumulate-at-zero-proof
kind: route
title: The relation s g s⁻¹ = g² ties the value of a bounded class on a new surface to the irrational rotation number of g
target: simplicial-volumes-of-one-group-accumulate-at-zero
requires: []
---
**The first objection, and why it does not apply.** A homogeneous quasimorphism on G has the same value on g and on sgs⁻¹ = g², so it is 0 on g. This is true, and the proof does not use quasimorphisms on G. A bounded class in H²(G; ℝ) gives a homogeneous quasimorphism φ on a central extension of G by ℝ. There the relation holds only up to a central element: if ŵ is a lift of a power of g and ŝ a lift of s, then ŝŵŝ⁻¹ = ρŵ² with a real number ρ. So φ(ŵ) = ρ + 2φ(ŵ), and ρ = −φ(ŵ). This number ρ need not be 0. For the class that extends the Euler class it is, up to sign, the translation number of a lift of a power of g, and this is irrational. It is also the value of the class on a closed surface.

Notation: Γ = SL_2(ℤ[1/2]), g with rows (0, −1) and (1, 1/2), G = ⟨Γ, s | sgs⁻¹ = g²⟩. A *quasimorphism* is a real function q on a group for which q(xy) − q(x) − q(y) is bounded. It is *homogeneous* if q(xⁿ) = nq(x) for all integers n. A homogeneous quasimorphism is invariant under conjugation and additive on commuting elements, and every quasimorphism q has a homogenization lim q(xⁿ)/n, which is a homogeneous quasimorphism.

## The facts about Γ

From Heuer and Löh, [arXiv 1911.06386](https://arxiv.org/abs/1911.06386), Proposition 3.1 and its proof:

- (Γ1) Γ is finitely presented, H_1(Γ; ℤ) is finite, and H_2(Γ; ℚ) ≅ ℚ.
- (Γ2) Γ has no nontrivial quasimorphisms. Since H_1(Γ; ℤ) is finite, every homogeneous quasimorphism on Γ is 0.
- (Γ3) H²_b(Γ; ℝ) = ℝ · e_b, where e_b is the bounded Euler class. The Euler class e in H²(Γ; ℤ) has a nonzero value on some class in H_2(Γ; ℤ).

We let SL_2(ℝ) act on the circle ℝP¹ and take e and e_b for this action. (For the action on rays instead of lines both change by a factor 2, which does not matter in (Γ3).) Let Γ~ be the group of all pairs (y, f), where y is in Γ and f : ℝ → ℝ is a lift of the action of y to the universal cover of the circle. (We take pairs because −1 in Γ acts trivially.) It is a central extension of Γ by ⟨z⟩ ≅ ℤ, where z = (1, translation by 1), and its class is e. The translation number rot~(y, f) = lim fⁿ(0)/n is a homogeneous quasimorphism on Γ~ with rot~(z) = 1. If y~ is a lift of y, then rot~(y~) modulo ℤ is the rotation number of y.

**The rotation number of g is irrational.** The eigenvalues of g are e^{±iψ} with 2cos ψ = 1/2. So g is conjugate in SL_2(ℝ) to the rotation of the plane by ψ or −ψ, and its rotation number on ℝP¹ is ±ψ/π modulo ℤ. If ψ/π were rational, then 2cos ψ = e^{iψ} + e^{−iψ} would be a sum of roots of unity, so an algebraic integer. But 1/2 is not an algebraic integer.

In particular g has infinite order. So g ↦ g² is an isomorphism ⟨g⟩ → ⟨g²⟩ of infinite cyclic groups, G is an HNN extension of Γ, and Γ ⊂ G. By (Γ1), G is finitely presented.

**Two classes.** By (Γ1) there are N ≥ 1 and elements a_i, b_i of Γ with g^N = [a_1, b_1] ⋯ [a_k, b_k]. In G we have [s, g^N] = g^{2N}g^{−N} = g^N. So

[s, g^N] · ([a_1, b_1] ⋯ [a_k, b_k])⁻¹ = 1 in G.

This is a product of k + 1 commutators, so it gives a homomorphism from the fundamental group of the closed oriented surface of genus k + 1 to G. Let u in H_2(G; ℤ) be the image of the fundamental class. By (Γ3) there is a class v in H_2(Γ; ℤ) with ⟨e, v⟩ = E ≥ 1. We write v also for its image in H_2(G; ℤ).

Let w~ = [a_1~, b_1~] ⋯ [a_k~, b_k~] in Γ~, where a_i~, b_i~ are lifts of a_i, b_i. It does not depend on the lifts, and it is a lift of g^N. So θ_0 := rot~(w~) is N times the rotation number of g modulo ℤ, and θ_0 is irrational.

## The key lemma

**Lemma.** Let α be a bounded class in H²(G; ℝ). There is a real number x with

⟨α, v⟩ = xE and ⟨α, u⟩ = −εxθ_0,

where ε is a sign that does not depend on α.

*Proof.* Let ω be a bounded cocycle for α with ω(1, y) = ω(y, 1) = 0 for all y. (Subtract the constant ω(1, 1) from a given one; it is a coboundary.) By (Γ3) there is a real x such that the restriction of its bounded class to Γ is x · e_b. So α restricts to x · e on Γ, and ⟨α, v⟩ = xE.

Let G^α be the central extension of G by ℝ given by ω: the set G × ℝ with the product (y, r)(y′, r′) = (yy′, r + r′ + ω(y, y′)). The function (y, r) ↦ r is a quasimorphism, because ω is bounded. Its homogenization φ is a homogeneous quasimorphism on G^α, and φ(r) = r for r in the central subgroup ℝ.

*The value on u.* Choose lifts ŝ of s and â_i, b̂_i of a_i, b_i in G^α, and let ŵ = [â_1, b̂_1] ⋯ [â_k, b̂_k]. This is a lift of g^N. The value of α on u is the product of the commutators of lifts, up to a sign ε that depends only on conventions:

⟨α, u⟩ = ερ, where ρ = [ŝ, ŵ] · ŵ⁻¹ ∈ ℝ.

So ŝŵŝ⁻¹ = ρŵ². We apply φ. The left side gives φ(ŵ), the right side ρ + 2φ(ŵ). Hence ρ = −φ(ŵ).

*The value φ(ŵ).* The restriction of α to Γ is x · e. So the part Γ^α of G^α over Γ is the central extension that one gets from Γ~ by the map ℤ → ℝ, 1 ↦ x. This gives a homomorphism ι : Γ~ → Γ^α that is the identity on Γ and has ι(z) = x. Since ŵ and w~ are products of commutators of lifts, and such products do not depend on the lifts, ι(w~) = ŵ. Consider q = φ∘ι − x · rot~ on Γ~. It is a homogeneous quasimorphism with q(z) = x − x = 0. Since z is central, q(yz) = q(y) for all y. So q comes from a homogeneous quasimorphism on Γ, and q = 0 by (Γ2). Therefore φ(ŵ) = x · rot~(w~) = xθ_0, and ⟨α, u⟩ = −εxθ_0. ∎

## Part 1

*A bounded class with x = 1 exists.* G is the fundamental group of a graph of groups with one vertex, with the countable vertex group Γ, and one edge, with the amenable edge group ⟨g⟩ ≅ ℤ. By Theorem 1 of Bucher, Burger, Frigerio, Iozzi, Pagliantini and Pozzetti ([arXiv 1305.2612](https://arxiv.org/abs/1305.2612)) there is an isometric embedding Θ : H²_b(Γ; ℝ) → H²_b(G; ℝ) that is right inverse to the restriction. Let β in H²(G; ℝ) be the image of Θ(e_b). By the lemma ⟨β, v⟩ = E and ⟨β, u⟩ = −εθ_0. Put θ = −εθ_0.

*Dimension.* The Mayer–Vietoris sequence of the HNN extension contains

H_2(⟨g⟩; ℚ) = 0 → H_2(Γ; ℚ) → H_2(G; ℚ) → H_1(⟨g⟩; ℚ) → H_1(Γ; ℚ) = 0.

So H_2(G; ℚ) has dimension 1 + 1 = 2. If av + bu = 0 in H_2(G; ℚ) with rational a, b, then aE + bθ = 0 by applying β, so a = b = 0. Hence v and u are a basis of H_2(G; ℚ), and a class in H²(G; ℝ) is determined by its values on v and u.

*The line.* By the lemma every bounded class α has the values xE and xθ on v and u, so α = xβ. Since β ≠ 0, the bounded classes are exactly the line ℝβ. If xβ is rational, then xE and xθ are rational, so x is rational, and x = 0 because θ is irrational. So 0 is the only integral bounded class in H²(G; ℝ), and β is not in the span of the integral bounded classes. ∎

## Part 2

By the duality between ℓ¹-homology and bounded cohomology (Löh, [arXiv 2205.14877](https://arxiv.org/abs/2205.14877), Proposition 2.3), ‖h‖_1 for h in H_2(G; ℝ) is the supremum of |⟨α, h⟩| over all α in H²_b(G; ℝ) with ‖α‖_∞ ≤ 1. The image of such an α in H²(G; ℝ) is xβ, where x · e_b is the restriction of α to Γ. So |x| · ‖e_b‖_∞ ≤ 1. The value |x| = 1/‖e_b‖_∞ is attained by Θ(e_b)/‖e_b‖_∞, since Θ is isometric. (Here ‖e_b‖_∞ > 0, because 1 ≤ E = ⟨e, v⟩ ≤ ‖e_b‖_∞ · ‖v‖_1.) With c = 1/‖e_b‖_∞ we get

‖h‖_1 = c · |⟨β, h⟩|, and ‖av + bu‖_1 = c · |aE + bθ|.

Since θ/E is irrational, |aE + bθ| takes arbitrarily small positive values for integers a, b. ∎

## Part 3

Let d ≥ 4, let M be a closed oriented connected hyperbolic manifold of dimension d − 2 ≥ 2, Λ = π_1(M) and P = G × Λ. The universal cover of M is contractible, so [M] is a class in H_{d−2}(Λ; ℝ), and its seminorm is ‖M‖.

*Finiteness.* P is finitely presented. The groups SL_2(ℤ) and Γ_0(2) have finite-dimensional rational homology in every degree, so the same holds for Γ = SL_2(ℤ) *_{Γ_0(2)} SL_2(ℤ), for its HNN extension G, and, by the Künneth formula, for P.

*Small integral classes.* For h = av + bu with integers (a, b) ≠ (0, 0) consider the integral class h × [M] in H_d(P; ℝ).

- *It is small if h is small:* ‖h × [M]‖_1 ≤ C(d) · ‖h‖_1 · ‖M‖, with a constant C(d) that depends only on d.
- *It is not zero in the seminorm.* There is a bounded class μ in H^{d−2}(Λ; ℝ) with ⟨μ, [M]⟩ = 1 (Gromov, Thurston). The cross product β × μ is bounded, and its value on h × [M] is ±⟨β, h⟩ = ±(aE + bθ) ≠ 0. A bounded class vanishes on classes of seminorm 0, so ‖h × [M]‖_1 > 0.

By part 2 we can choose (a, b) with ‖h‖_1 positive and as small as we like. So the set of all ‖k‖_1 for integral k in H_d(P; ℝ) contains arbitrarily small positive numbers.

*Manifolds.* By Theorem 1.7 of Löh, (1) ⇒ (2), for d ≥ 4 and a finitely presented group P with H_d(P; ℝ) of finite dimension: if the simplicial volumes of the closed oriented connected d-manifolds with fundamental group P had a gap at zero, then the values ‖k‖_1 of the integral classes would have one. They have none. So for every ε > 0 there is such a manifold N with 0 < ‖N‖ < ε. ∎
