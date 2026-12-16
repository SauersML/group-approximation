---
rg: 2
id: matrix-gap-of-a-linear-system-bounds-its-game-proof
kind: route
title: "Turn the state into a positive matrix, cut it at a good level, and take signs"
target: matrix-gap-of-a-linear-system-bounds-its-game
requires: [explicit-gap-for-linear-systems-from-2v, linear-system-of-232-equations-separates-quantum-models]
---

`‖a‖^2 = tr(a*a)` is the Hilbert--Schmidt norm without normalization. Pairs `(e,v)` are always pairs in which `v` occurs in `e`.

Suppose that a finite-dimensional strategy loses with probability `δ ≤ p ε^4 / (288 κ^4 n)`. We construct symmetries in some `M_d(C)` that solve the system up to `ε`. This proves item 1 for finite-dimensional strategies, and limits follow because the bound is a closed condition.

## 1. A positive matrix

Enlarging the two spaces, we may assume that the state is a unit vector `ψ` (purification), that all measurements are projective (Naimark), and that both spaces are `C^N` (add a summand on which the measurements are arbitrary projective ones with allowed answers; outcomes that Naimark's theorem leaves unused are given to an allowed answer). So Alice has for each equation `e` commuting symmetries `A_ev`, `v` in `e`, whose product is exactly the right side `s_e`. Bob has a symmetry `B'_v` for each variable.

Write `ψ = Σ K_ij e_i ⊗ f_j`. Then `(A ⊗ B')ψ` has the matrix `A K B'^T`. Let `K = U|K|` with `U` unitary. Replace `A_ev` by `U* A_ev U`, `K` by `|K|`, and put `B_v = B'_v^T`, again a symmetry. The new `A_ev` still commute for fixed `e` and have product `s_e`. So `K ≥ 0`, `‖K‖ = 1`, and the players lose on the pair `(e,v)` with probability `(1 - <ψ, A_ev ⊗ B'_v ψ>)/2`. Put `η_ev = ‖A_ev K - K B_v‖`. Then `η_ev^2 = 2 - 2<ψ, A_ev ⊗ B'_v ψ>` is four times this probability. Pairs in which `v` does not occur in `e` are never lost, so `δ = Σ p(e,v) η_ev^2/4 ≥ p Σ η_ev^2/4`, and

    θ^2 := Σ_(e,v) η_ev^2 ≤ 4δ/p.                                   (1)

## 2. Bob's symmetries almost commute with K

**Lemma 1.** For symmetries `A, B` and `K ≥ 0` we have `‖BK - KB‖ ≤ √2 ‖AK - KB‖`.

*Proof.* Let `L = K^(1/2)`. By cyclicity `tr(AKBK) = tr((LAL)(LBL))`, a real number, and by Cauchy and Schwarz it is at most `(tr(AKAK) + tr(BKBK))/2 ≤ (tr K^2 + tr(BKBK))/2`. Therefore

`‖BK - KB‖^2 = 2 tr K^2 - 2 tr(BKBK) ≤ 4 tr K^2 - 4 tr(AKBK) = 2 ‖AK - KB‖^2`. QED

(This is a case of the inequality of Araki and Yamagami for absolute values.) Since `(A - B)K = (AK - KB) + (KB - BK)`, also

`‖(A_ev - B_v)K‖ ≤ (1 + √2) η_ev`.  (2)

## 3. The cut

For `t > 0` let `P_t` be the spectral projection of `K` for the interval `(√t, ∞)`. Then `∫ P_t dt = K^2`, with the integral over all `t > 0`. So `∫ tr(P_t) dt = 1`, and by (2)

`∫ Σ_(e,v) ‖(A_ev - B_v)P_t‖^2 dt = Σ_(e,v) ‖(A_ev - B_v)K‖^2 ≤ (3 + 2√2) θ^2 ≤ 6θ^2`.  (3)

**Lemma 2 (Connes).** `∫ ‖B P_t - P_t B‖^2 dt ≤ 2 ‖BK - KB‖` for each symmetry `B`.

*Proof.* Let `K' = BKB`, with spectral projections `P'_t = B P_t B`. Let `K = Σ λ_i |e_i><e_i|` and `K' = Σ μ_j |f_j><f_j|` in orthonormal bases, and `w_ij = |<e_i, f_j>|^2`. For functions `g, h` we have `‖g(K) - h(K')‖^2 = Σ w_ij |g(λ_i) - h(μ_j)|^2`. The number `|1(λ_i > √t) - 1(μ_j > √t)|^2` is 1 for `t` in an interval of length `|λ_i^2 - μ_j^2|` and 0 otherwise. So

`∫ ‖P_t - P'_t‖^2 dt = Σ w_ij |λ_i - μ_j| (λ_i + μ_j) ≤ (Σ w_ij (λ_i - μ_j)^2)^(1/2) (Σ w_ij (λ_i + μ_j)^2)^(1/2) = ‖K - K'‖ ‖K + K'‖`,

and `‖K + K'‖ ≤ 2`. Finally `‖P_t - P'_t‖ = ‖B P_t - P_t B‖` and `‖K - K'‖ = ‖BK - KB‖`. QED

For each variable `v` choose one equation `e(v)` that contains it. By Lemma 2, Lemma 1 and Cauchy--Schwarz for the `n` different pairs `(e(v), v)`,

`∫ Σ_v ‖B_v P_t - P_t B_v‖^2 dt ≤ 2√2 Σ_v η_(e(v),v) ≤ 2√(2n) θ`.  (4)

Let `S = 2√(2n) θ + 6θ^2`. By (3) and (4) the integral of

`S tr(P_t) - Σ_v ‖B_v P_t - P_t B_v‖^2 - Σ_(e,v) ‖(A_ev - B_v)P_t‖^2`

is at least 0. The integrand is 0 where `P_t = 0`, and the set of `t` with `P_t ≠ 0` has positive measure. So the integrand is at least 0 for some `t` with `P_t ≠ 0`. Fix this `t`, and let `P = P_t`, `d = tr P ≥ 1`. For matrices `a` let `|a P|^2 = ‖aP‖^2/d`, which is the norm of the claim for `a` in `P M_N P = M_d(C)`. With `c_v = ‖B_v P - P B_v‖^2/d` and `a_ev = |(A_ev - B_v)P|^2` we have `c_v + a_ev ≤ S` for every pair.

## 4. Signs

Let `b_v = P B_v P`, a self-adjoint contraction in `P M_N P`, and let `σ_v` be its sign, with value 1 on the kernel. It is a symmetry in `P M_N P`. Since `(1 - |s|)^2 ≤ 1 - s^2` for `-1 ≤ s ≤ 1`,

`‖σ_v - b_v‖^2 ≤ tr(P - b_v^2) = tr(P B_v (1-P) B_v P) = ‖(1-P) B_v P‖^2`.

The matrix `B_v P - P B_v` is the sum of `(1-P)B_v P` and `-P B_v (1-P)`, which are orthogonal and have the same norm. So `‖(1-P)B_v P‖^2 = d c_v/2`. As `(σ_v - B_v)P = (σ_v - b_v) - (1-P)B_v P` is again an orthogonal sum, `|(σ_v - B_v)P|^2 ≤ c_v`. Hence

`|(A_ev - σ_v)P| ≤ √a_ev + √c_v ≤ √(2S) =: β`.  (5)

**The equations.** Let `x_1, ..., x_j` be the variables of `e` in any order, `j ≤ k`, and write `A_i`, `σ_i`. In

`A_1 ... A_j P - σ_1 ... σ_j = Σ_i A_1 ... A_(i-1) (A_i - σ_i) P σ_(i+1) ... σ_j`

(use `σ_i = σ_i P = P σ_i`; for `i = j` the last product is `P`) the factors on the left are unitary and those on the right are unitary in `P M_N P`. So each term has norm at most `β`. Since `A_1 ... A_j = s_e`, the product `σ_1 ... σ_j` differs from `s_e` by at most `kβ`. In the same way `σ_1σ_2` and `σ_2σ_1` differ from `A_1A_2P = A_2A_1P` by at most `2β`, so `|σ_1σ_2 - σ_2σ_1| ≤ 4β`.

So the `σ_v` solve the system up to `κβ = κ√(2S)`.

## 5. The constant

By (1) and the assumption on `δ`, `θ^2 ≤ ε^4/(72 κ^4 n)`, that is `θ ≤ ε^2/(6κ^2 √(2n))`. So `2√(2n) θ ≤ ε^2/(3κ^2)`, and `6θ^2 ≤ ε^4/(12κ^4 n) ≤ ε^2/(192κ^2)` because `ε ≤ 1` and `κ ≥ 4`. Together `S < ε^2/(2κ^2)`, and `κ√(2S) < ε`. This proves item 1.

*Items 2 and 3.* By `explicit-gap-for-linear-systems-from-2v` no symmetries in matrices solve either list up to `ε = 10^-440`. Here `κ = 4`. For the first list `n = 191`, and `288 · 256 · 191 = 14,082,048`. With `p = 1/906` the loss is at least `10^-1760 / (906 · 14,082,048) > 10^-1760 / (1.28 · 10^10) > 10^-1771`. With `p = 1/(232 · 191) = 1/44312` it is more than `10^-1760 / (6.3 · 10^11) > 10^-1772`. For the second list `n = 379`, `p = 1/1242`, and `1242 · 288 · 256 · 379 < 3.5 · 10^10`, so the loss is more than `10^-1771`. The perfect commuting-operator strategy for the first list is item 3 of `linear-system-of-232-equations-separates-quantum-models`. QED
