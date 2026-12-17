---
rg: 2
id: when-the-infinite-empire-appears-proof
kind: route
title: "Stop the clock and enlarge the squares: the product bounds improve by a constant factor per scale at no cost in time"
target: when-the-infinite-empire-appears
requires: [empires-percolate-iff-the-osgood-integral-is-finite, regular-rates-percolate-iff-the-osgood-integral-is-finite]
---

[E] is `empires-percolate-iff-the-osgood-integral-is-finite-proof`, [R] is `regular-rates-osgood-criterion-proof`. The notation is that of these pages: `|A|` number of cells, `L(A,B)` number of common sides, `diam` in the maximum norm, `s = 2^-15`, `I(f) = ∫_1^∞ dx/(x f(x))`. At time 0 every cell is an empire.

## 1. Statement

**Theorem.** Let `f: [1,∞) → (0,∞)` be nondecreasing.

* **(a)** There are universal constants `c_1, c_2 > 0` such that the following holds for every `f`. If `r(A,B) ≤ f(4 min(|A|,|B|))` for all adjacent `A, B`, in the plane or on a torus, then `P(diam of the empire of 0 at time T ≥ M) → 0` as `M → ∞`, uniformly in the size of the torus, for every

  `T < c_1 ∫_{c_2}^∞ dx/(x f(x))`.

* **(b)** There is a universal constant `C` such that the following holds for every `f` with `I(f) < ∞`. If `r(A,B) ≥ f(L(A,B))` for all adjacent `A, B` in the plane, then with probability at least `1/2` there is an infinite empire at time `C (1/f(1) + I(f))`. If the process is ergodic under translations, the probability is 1.

* **(c)** Let `h` be nondecreasing with `h(x^2) ≤ D h(x)` for all `x ≥ 1`. There is `t* > 0`, which depends on `h` only, such that for all processes on tori with `r(A,B) ≤ h(max(|A|,|B|))` and all `T < t*`

  `sup_n P_n(diam of the empire of 0 at time T ≥ M) → 0` as `M → ∞`.

## 2. Proof of (a)

Let `x = 10^-4`, `M_0 = 4^7`, `M_j = K^j M_0` with the constant `K` of [E, Proposition 6], `t_0 = 0`, `t_{j+1} = t_j + s/(2f(4M_{j+1}^2))`. By [E, section 5], `H(M_j, x, t_j)` holds for all `j`: for separated squares `b_1, ..., b_m` of side `M_j`,

`E Π_k X^{M_j}_{b_k}(t_j) ≤ x^m`.

Let `t* = lim t_j`. As `∫_{4M_j^2}^{4M_{j+1}^2} dx/(x f(x)) ≤ 2 log K/f(4M_j^2)`,

`t* = (s/2) Σ_{j ≥ 1} 1/f(4M_j^2) ≥ (s/(4 log K)) ∫_{4M_1^2}^∞ dx/(x f(x))`.

So we may take `c_1 = s/(4 log K)` and `c_2 = 4M_1^2`.

*Larger squares at the same time.* Suppose that `H(M,x',t)` holds with `x' ≤ 10^-4`. The first part of the proof of [E, Proposition 6], before time moves, gives for separated squares `b_1, ..., b_m` of side `KM`

`E Π_k X^{KM}_{Λ'_k}(t) ≤ (A_3 K^-1 x')^m`.

Since `b_k ⊂ Λ'_k` we have `X_{b_k} ≤ X_{Λ'_k}`. In [E] `K ≥ 64 A A_3`, where we may assume `A ≥ 1`. So `H(KM, x'/64, t)` holds.

Now let `T < t*`, and choose `J` with `t_J ≥ T`. Then `H(K^a M_J, 64^-a x, t_J)` holds for all `a ≥ 0`. Let `b` be a square of side `K^a M_J` that contains 0. If the empire of 0 has diameter `≥ K^a M_J` at time `T`, then also at time `t_J`, and `X_b(t_J) ≥ 1`. The probability is at most `64^-a x`, and this tends to 0 as `a → ∞`. (So at each fixed time `T < t*` it is at most a constant times `M^{-log 64/log K}` for diameter `≥ M`.) On a torus of size `n` we need `n ≥ 100 K^{a+1} M_J` for this; for smaller `n` the diameter is less than `100 K^{a+1} M_J`. ∎

## 3. Proof of (b)

We only have to read off the time in [E, sections 6 to 9]. There `ℓ_0` has to exceed a universal constant. We fix it, so large that also `2ℓ_0^-6 ≤ 1/2` and `x_0 = ℓ_0^{1/4}/40 ≥ 1`. It is shown there that `P(ζ > T) ≤ 2ℓ_0^-6` for the first time `ζ` with an infinite empire and

`T = 4ℓ_0^2/f(1) + Σ_{i ≥ 0} 600 log ℓ_i/g(x_i)`, `g(x) = min(f(√x), f(1)√x)`.

The term with `i = 0` is at most `600 log ℓ_0/f(1)`, as `g(x_0) ≥ f(1)`. The others add up to at most `4800 ∫_{x_0}^∞ dx/(x g(x)) ≤ 4800 (2I(f) + 2/f(1))`. So `T ≤ C(1/f(1) + I(f))`. For ergodic processes the event `{ζ ≤ T}` has probability 0 or 1. ∎

## 4. Proof of (c)

If `I(h) = ∞`, this is the Theorem in [R], for every `T`. The proof there works with a time `t_J` and with squares of side at most `M_J`. We go on to larger squares, and leave the time at `t_J`. In [R] the assumption `I(h) = ∞` is used only to know that `t_j → ∞`. So sections 1 to 4 of [R] also hold for `I(h) < ∞`, for every `J`.

Take `x = 10^-10` and `K` as in [R]. Let `M_0` be large enough for all purposes of [R] when all times are at most 1; this depends on `h` only. Let `M_j`, `H_j`, `F_j`, `t_j` be as in [R], for all `j ≥ 0`, and `t* = sup {t_j : t_j ≤ 1}`. We may assume `h(1) ≥ 1`, since a larger `h` makes the claim stronger; then `t_1 = s/(4F_0) ≤ 1` and `t* ≥ t_1 > 0`. Let `T < t*`, and let `J` be an index with `T ≤ t_J ≤ 1`. Sections 1 to 4 of [R] hold for this `J`: the time `T` enters there only through the bound for `t_J` in (2).

For `i > J` let `M_i = K^i M_0` as before. A square `b` of side `M_i` is *clean* if at no time `t < t_J` a giant of diameter `≥ M_i^{1/5}` touches `N(b)`. Put

`x_J = x`, `x_{i+1} = (x_i + M_i^-25)/128` for `i ≥ J`. So `x_i ≤ x`, and `x_i → 0`.

**Claim.** Let `i ≥ J`, let `Λ` be a family of leaves `(b,j,m,I)` with `j < J`, and let `c_1, ..., c_r` be squares of side `M_i`, all separated, on a torus with `n ≥ 100 M_i`. Then

`E[ Π_{λ ∈ Λ} 1_{E_λ} · Π_k X_{c_k}(t_J) 1{c_k is clean} ] ≤ x^{|Λ|} x_i^r`.

*Proof.* For `i = J` this is (7) in [R]. Suppose it holds for `i`, and let `b_1, ..., b_r` be squares of side `M_{i+1}`. Again `X_{b_k} ≤ X_{Λ'_k}`, and by the proof of [E, Proposition 6] `X_{Λ'_k}(t_J)` is at most a sum of products of variables `X_c(t_J)`, with separated squares `c` of side `M_i` within `M_{i+1}` of `Λ'_k`. If each factor is replaced by a number `x' ≤ 10^-4`, the sum is at most `A_3 K^-1 x' ≤ x'/128`. So it is enough that each of these squares `c` contributes at most a factor `x_i + M_i^-25`:

`E[ Π_Λ 1_{E_λ} · Π_k 1{b_k is clean} · Π_c X_c(t_J) ] ≤ x^{|Λ|} (x_i + M_i^-25)^{number of the c}`.

This is shown as (8) in [R]. If `c` is clean, it contributes `x_i`, by the claim for `i`. If `c` belongs to `b_k` and is not clean, then a giant of diameter `≥ M_i^{1/5}` touches `N(c)` before `t_J`. The chain of Lemma 1 in [R] from a common cell does not leave `N(b_k)`, since `b_k` is clean and so all giants on it have diameter `< M_{i+1}^{1/5}`. It ends with a `(k',k')`-top with `M_i^{1/10} ≤ ρ_{k'} ≤ M_{i+1}^{1/5}`, and this top gives a family `Λ_c` of leaves with `j < J`, by (3) in [R]. The whole family stays separated, for the same reasons as there. By (5) in [R] and `X_c ≤ M_i^2`, the sum of `X_c x^{|Λ_c|}` over all choices is at most `300 M_i^4 M_i^-30 ≤ M_i^-25`. ∎

*End.* Let `b` be a square of side `M_i` that contains 0, with `i ≥ J`, and `n ≥ 100 M_i`. If the empire of 0 has diameter `≥ M_i` at time `T`, then `X_b(t_J) ≥ 1`. By the claim this has probability at most `x_i` together with "`b` is clean". If `b` is not clean, then as in [R, section 5] there is a `(k,k)`-top with `ρ_k ≥ M_i^{1/10}` at a distance of at most `ρ_k^11` from `b`, and the probability is at most `Σ ρ_k^{23-300}` over these `k`. Both bounds tend to 0 as `i → ∞`. For `n < 100 M_i` the diameter is less than `100 M_i`. ∎
