---
rg: 2
id: groups-asymptotic-to-translations-are-hyperlinear-proof
kind: route
title: Compress the action on square-integrable functions to finitely many waves in each small cell of a long window
target: groups-asymptotic-to-translations-are-hyperlinear
requires: []
---

**Conventions.** If f'(x) → 1, then f(x)/x → 1, and f is strictly increasing near infinity; so 𝓓 is a group: (f∘g)' = (f'∘g)·g' → 1, and similarly for inverses. For a matrix or operator X on a Hilbert space of finite dimension d let tr X be the trace divided by d, and ‖X‖₂ = (tr X*X)^(1/2). A group is hyperlinear if every finitely generated subgroup embeds in the unitary group of a tracial ultraproduct of matrix algebras. So we may assume that G is countable.

**What we show.** For every finite set S ⊂ G and every ε > 0 there are a Hilbert space 𝓗 of finite dimension and contractions V_f on 𝓗 (f ∈ S ∪ SS) with

1. ‖V_f V_g − V_{fg}‖₂ ≤ ε for f, g ∈ S,
2. ‖V_f* V_f − 1‖₂ ≤ ε for f ∈ S,
3. |tr V_f| ≤ 1 − δ_f/2 for f ∈ S, f ≠ 1, where δ_f > 0 is the number δ of the theorem for f.

This suffices. Take finite sets S₁ ⊂ S₂ ⊂ … with union G, and ε = 1/n for S_n. In the tracial ultraproduct the V_f give elements u_f with u_f u_g = u_{fg} and u_f* u_f = 1. So the u_f are unitary, f ↦ u_f is a homomorphism, and u_f ≠ 1 for f ≠ 1 because |τ(u_f)| ≤ 1 − δ_f/2.

## 1. The space

Choose T₀ and C¹ representatives, denoted by the same letters, of all f ∈ S ∪ SS on [T₀, ∞), with derivative between 1/2 and 2, such that (fg)(x) = f(g(x)) whenever f, g ∈ S, x ≥ T₀ and g(x) ≥ T₀. For such f and for φ ∈ L²(ℝ) with support in [T₀, ∞) let

(U_f φ)(y) = φ(f⁻¹(y))·((f⁻¹)'(y))^(1/2) for y in the image of f, and 0 for other y.

Then U_f is isometric, and U_f U_g φ = U_{fg} φ if f, g ∈ S and the supports of φ and U_g φ are in [T₀, ∞).

Let a natural number M ≥ 1 and η ∈ (0, 1/2] be given. Choose T so large that T/2 ≥ T₀ and, for all f ∈ S ∪ SS and x ≥ T/2,

|f'(x) − 1| ≤ η and |f(x) − x| ≤ ηx,

and that |{x ∈ [T,2T] : f(x) ≠ x}| ≥ δ_f T for all f ≠ 1 in S. Let n ≥ 1/η be a natural number, still to be chosen, ℓ = T/n, and let I_j = [T + jℓ, T + (j+1)ℓ), 0 ≤ j < n, be the *cells* of the window [T, 2T). For integers m let

e_{j,m}(x) = ℓ^(−1/2)·e^(2πimx/ℓ) for x ∈ I_j, and 0 elsewhere.

For fixed j these functions, m ∈ ℤ, are an orthonormal basis of L²(I_j). Let 𝓗 be spanned by all e_{j,m} with 0 ≤ j < n and |m| ≤ M, let P be the orthogonal projection onto 𝓗, and V_f = P U_f restricted to 𝓗. The dimension of 𝓗 is n(2M+1), and V_f is a contraction. As |g(x) − x| ≤ x/2, all functions U_g φ with φ ∈ 𝓗 have support in [T/2, ∞).

## 2. The trace

Let f ∈ S, f ≠ 1. Call the cell I_j *moved* if |f(x) − x| ≥ ℓ for all x ∈ I_j. In a moved cell f(x) − x has constant sign. If it is positive, then f(x) ≥ f(T+jℓ) ≥ T + (j+1)ℓ for all x ∈ I_j. If it is negative, then f(x) ≤ x − ℓ < T + jℓ. So f(I_j) does not meet I_j, and ⟨U_f e_{j,m}, e_{j,m}⟩ = 0 for all m. Hence |tr V_f| is at most the proportion of cells that are not moved. Every x ∈ [T,2T) with f(x) ≠ x is in a moved cell for all large n, since f is continuous. So the total length of the moved cells has, for n → ∞, a lower limit of at least δ_f T. For all large n the proportion of moved cells is at least δ_f/2 for all f ≠ 1 in S. We fix such an n. This gives 3.

## 3. Few waves are lost

**Lemma.** There is a number κ(M, η), with κ(M, η) → 0 if first η → 0 and then M → ∞, such that ‖(1−P)U_f P‖₂² ≤ κ(M, η) for all f ∈ S. Here the norm is normalized by the dimension of 𝓗, that is, the left side is the average of ‖(1−P)U_f e_{j,m}‖² over all j and m.

*Proof.* Fix f, j and m, let a = T + jℓ and c = f(a) − a. Compare h = U_f e_{j,m} with

h₀(y) = ℓ^(−1/2)·e^(2πim(y−c)/ℓ) for y ∈ [a+c, a+c+ℓ), and 0 elsewhere.

*(i) h is close to h₀.* The function h is supported in f(I_j) = [a+c, a+c+ℓ') with |ℓ' − ℓ| ≤ ηℓ. If y = f(x) with x ∈ I_j, then (y − c) − x = (f(x) − x) − (f(a) − a) has absolute value at most ηℓ. So where both functions are not 0, their phases differ by at most 2πMη. The factor ((f⁻¹)')^(1/2) is between (1+η)^(−1/2) and (1−η)^(−1/2), so it differs from 1 by at most η. So |h − h₀| ≤ ℓ^(−1/2)(2πM+1)η there. On the remaining set, of length at most ηℓ, only one of the functions is not 0, and it is at most (2/ℓ)^(1/2). So

‖h − h₀‖² ≤ (2πM+1)²η² + 2η ≤ 60M²η.

*(ii) Cells near the ends of the window.* Suppose that [a+c, a+c+ℓ) is not contained in [T, 2T). As |c| ≤ 2ηT = 2ηnℓ, this happens for at most 2(2ηn + 1) ≤ 6ηn values of j. For these we use ‖(1−P)h‖² ≤ 1.

*(iii) The other cells.* Now [a+c, a+c+ℓ) meets at most two cells I_k. On I_k the function h₀ is a constant of absolute value 1 times e_{k,m} times the indicator function of an interval. So for m' ≠ m its inner product with e_{k,m'} is, up to a factor of absolute value 1, the integral of ℓ^(−1)·e^(2πi(m−m')x/ℓ) over an interval, and this is at most 1/(π|m−m'|) in absolute value. Put q = M + 1 − |m| ≥ 1. If |m'| > M, then |m − m'| ≥ q. So

‖(1−P)h₀‖² ≤ 2·Σ_{|m'|>M} 1/(π²(m−m')²) ≤ 2·2·Σ_{r≥q} 1/(π²r²) ≤ 4/π²·2/q ≤ 1/q.

The average of 1/q over all m with |m| ≤ M is at most λ_M = (2/(2M+1))·(1 + log(M+1)).

Together, with ‖(1−P)h‖² ≤ 2‖h−h₀‖² + 2‖(1−P)h₀‖², the average of ‖(1−P)U_f e_{j,m}‖² is at most

κ(M, η) = 120M²η + 6η + 2λ_M. ∎

## 4. End of the proof

Let κ = κ(M, η). For f, g ∈ S we have on 𝓗

V_f V_g − V_{fg} = P U_f P U_g − P U_f U_g = −P U_f (1−P) U_g,

V_f* V_f − 1 = P U_f* P U_f − P U_f* U_f = −P U_f* (1−P) U_f.

(In the first line (1−P)U_gφ has support in [T/2, ∞), where U_f is defined and isometric.) So both have ‖·‖₂ ≤ κ^(1/2). Now choose M with 2λ_M ≤ ε²/2, then η with 120M²η + 6η ≤ ε²/2, then T, then n. This gives 1 and 2. ∎

## 5. The order

Suppose that no f ≠ 1 in G has fixed points near infinity. For f ≠ g in G the function f⁻¹∘g has no fixed points near infinity, so f(x) − g(x) has no zeros there, and it has a constant sign. So f < g, if f(x) < g(x) for all large x, is a total order. It is invariant from both sides, since all elements are increasing near infinity and tend to +∞.
