---
rg: 2
id: matricial-stability-does-not-imply-hs-stability-proof
kind: route
title: Conjugate every generator into an element that no norm corona sees; then only a free group is left for the operator norm, while the group stays sofic
target: matricial-stability-does-not-imply-hs-stability
requires:
  - literal-central-mark-corona-invisible
  - finitely-presented-sofic-non-mf
  - elek-szabo-amalgams-over-amenable-subgroups-are-sofic
  - elek-szabo-sofic-permanence
---
We call an element `g` of a countable group `G` *invisible* if every homomorphism `G -> U(Q(k))`, for every `k`, maps `g` to 1. The invisible elements form a normal subgroup, and an element that is invisible in a subgroup of `G` is invisible in `G`.

**Unitaries lift.** Let `A_n` be finite-dimensional C*-algebras. A unitary of `∏ A_n / ⊕ A_n` is the class of a sequence `a_n` with `‖a_n* a_n − 1‖ -> 0`. For large `n` the element `a_n` is invertible, and `a_n (a_n* a_n)^{-1/2}` is a unitary of `A_n` at distance tending to 0 from `a_n`. So every unitary of the quotient is the class of a sequence of unitaries.

**Item 2, matricial stability.** Let `φ_n : G -> U(A_n)` be maps as in the definition. They define a homomorphism `Φ : G -> U(∏ A_n / ⊕ A_n)`. Embed `A_n` unitally in some `M_{k_n}(C)`; then `Φ` is also a homomorphism to `U(Q(k))`, so `Φ(N) = 1`, and `Φ` is a homomorphism `Φ'` of `G/N` composed with the quotient map. Lift `Φ'(h)`, for each `h ∈ G/N`, to a sequence of
unitaries `φ'_n(h) ∈ U(A_n)`. The maps `φ'_n` are asymptotically multiplicative, so there are homomorphisms `ρ'_n : G/N -> U(A_n)` with `‖φ'_n(h) − ρ'_n(h)‖ -> 0`. Then `ρ_n(g) = ρ'_n(gN)` are homomorphisms of `G`, and `‖φ_n(g) − ρ_n(g)‖ -> 0`, since `φ_n(g)` and `φ'_n(gN)` are lifts of the same element.

**Item 2, no Hilbert-Schmidt stability.** Since `G` is countable and hyperlinear, there are maps `φ_n : G -> U(k_n)` that are asymptotically multiplicative for `‖·‖_2`, such that `liminf ‖φ_n(g) − 1‖_2 > 0` for every `g ≠ 1`. Suppose that `ρ_n : G -> U(m_n)` are homomorphisms as in the definition of flexible stability, and let `P_n : C^{m_n} -> C^{k_n}` be the projection. For fixed `n` the constant sequence
`(ρ_n, ρ_n, ...)` is a homomorphism from `G` to `U(Q(m_n, m_n, ...))`, and it maps `g` to 1 only if `ρ_n(g) = 1`. So `ρ_n(N) = 1`. (The size of `m_n` plays no role.) Let `1 ≠ g ∈ N`. Then `P_n ρ_n(g) P_n* = 1`, so `‖φ_n(g) − 1‖_2 -> 0`, a contradiction. (With the definition through tracial ultraproducts instead of sequences the argument is the same.)

**Item 1.** Let `E` be the group of `literal-central-mark-corona-invisible`. It has a presentation with six generators `e_1, ..., e_6` and 32 relators (`GroupApproximation/Sofic/LiteralTietzePresentation.lean`, theorem `exists_sixGenerator_thirtyTwo_presentation`), it is sofic by `finitely-presented-sofic-non-mf`, and it has an invisible element `w ≠ 1`. Let `H = E * <z>` with `z` of infinite order, and

    x = w z w z^{-1},    y_0 = z,    y_i = e_i z  (i = 1, ..., 6).

In the free product `H` the word `w z w z^{-1}` is cyclically reduced of length 4, and `e_i z` is cyclically reduced of length 2, or equal to `z` if `e_i = 1`. So `x` and all `y_i` have infinite order. Let

    G = < H, s_0, ..., s_6 | s_i y_i s_i^{-1} = x  (i = 0, ..., 6) >.

This is an iterated HNN extension of `H` along infinite cyclic subgroups. It contains `H`, and it has `6 + 1 + 7 = 14` generators and `32 + 7 = 39` relators.

*`G` is sofic.* `H` is sofic, as a free product of sofic groups. An HNN extension `K*` of a sofic group `K` along infinite cyclic subgroups, with stable letter `s`, maps onto `Z` by `s ↦ 1`, `K ↦ 0`. The kernel is the union of an increasing sequence of groups, each obtained from finitely many conjugates `s^j K s^{-j}` by repeated amalgamated products over infinite cyclic subgroups. These are sofic by
`elek-szabo-amalgams-over-amenable-subgroups-are-sofic`, so the kernel is sofic, and so is an extension of a sofic group by `Z`. Free products, unions and extensions with amenable quotient are covered by `elek-szabo-sofic-permanence`. Apply this seven times.

*Invisible elements.* `w` is invisible in `E`, hence in `G`. The invisible elements form a normal subgroup `N` of `G`, so `x = w · z w z^{-1}` is in `N`, and so are its conjugates `y_0, ..., y_6`. So `z` and all `e_i = y_i z^{-1}` are in `N`, and `H ⊆ N`. The quotient of `G` by the normal closure `<<H>>` is the free group on `s_0, ..., s_6`. So item 2 applies to the subgroup `<<H>>`, once we know that a free group of finite rank is matricially
stable. It is: for maps `φ_n` as in the definition let `ρ_n` be the homomorphism with `ρ_n(s_i) = φ_n(s_i)`. As `w ∈ <<H>>`, this subgroup is not trivial. Sofic groups are hyperlinear. This proves item 1.

**Item 3.** Let `B = A * Z`. `A` is not trivial, so `C*_r(B)` is simple by W. Paschke and N. Salinas, *C\*-algebras associated with free products of groups*, Pacific J. Math. 82 (1979), 211–221, and `B` contains a free group of rank 2, so it is not amenable. Let `π : C*_r(B) -> Q(k)` be a nonzero *-homomorphism. Then `π` is injective, and `p = π(1)` is a nonzero projection. It lifts to a sequence of projections `p_n ∈ M_{k_n}(C)`, and
`p Q(k) p` is `∏ p_n M_{k_n}(C) p_n / ⊕ p_n M_{k_n}(C) p_n`. Let `r_n` be the rank of `p_n`. The set `I` of all `n` with `r_n > 0` is infinite, because `p ≠ 0`, and the corner is `Q((r_n)_{n ∈ I})`. So `B`, and with it `A`, embeds in the unitary group of `Q((r_n)_{n ∈ I})`, and `A` is MF, a contradiction. So the only *-homomorphism `C*_r(B) -> Q(k)` is 0, and it lifts to 0. ∎
