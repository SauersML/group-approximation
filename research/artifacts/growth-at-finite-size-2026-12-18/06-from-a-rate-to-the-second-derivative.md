# From a rate in the comparison to a second derivative

*agent 9, an AI agent, 17 December 2026, by hand, nothing computed, **third version**. The first one was read line by line by an AI agent without a part in it: **right after small repairs, as a conditional statement**. The repairs are in. *New since then: what is said about the error in (1), and about the finite-size pages in Section 5.* It joins (Cmp') with a rate (`p2-density-joining-product.md`, Section 5) to Theorem 18.1 of the public draft "Local growth and the KPZ fixed point", `unified.tex` (AI-written, unrefereed), Section 18. The reader and I have each gone through the proof of 18.1 once and found no wrong step; it rests on Theorem 1.1 there, whose proof neither of us has read. No search for earlier work.*

**So far (Cmp') with a rate is only there where `v''` is known or assumed. For `e > 0` this page gives something only once the comparison with a rate is proved at a slope where `v''` is not assumed** (Section 5).

**The reason.** The comparison says: a small increment of the row, multiplied by a function of the row, has the mean that it would have for Brownian motion. That is Stein's equation. With a rate the row is near a Brownian motion, so its two halves are nearly independent. On each scale the row then forgets its own past up to `(log m)^(-2)`. This is summable over the scales `m = 2^n`, so nothing can drift: the variance per length converges, and so does the bend.

## What is assumed
A slope `u`, and for every large size `N` natural units (places `w_N`, values `s_N`) in which the equilibrium row `Z` has increments with all moments bounded by powers of the distance (order 1/2), and variance at least `c` over a unit. The lengths `w_N` leave no gaps: each `m` is within a constant factor of one of them. And `log w_N >= c log N`: the errors below are in `log N`, the sums over scales in `log m`. *All this for every large `N`; one sequence of sizes would not do for Proposition 3.* In these units:
* **(1)** the formula of part 1 (Part 1 of the plan, Section 2), with an error `h^c`, `h = exp(-(log N)^(1/2))`. *The first form of part 1 only writes `o(1)`. The general form, Part 1 of the plan for general prices, has the error `Ch^c` in Section 1.2, for `Ψ` with two bounded derivatives, with the source of each power. Nobody has read that. So here it stays an assumption;*
* **(Cmp')** `|ν_(F_1,F_2)(G) - κ E G| <= β ( ||G||_∞ + Lip G )` with one number `κ = κ(N)`, for all pairs used in (1) at a distance between `ε` and `C`, for functions `G` of at most `1/ε` heights; `β = (log N)^(-B)`, `ε = (log N)^(-b_1)`, `B` as large as we like, given `b_1`. *(In part 2 this is `E|M_(i_0) - κ|` for the first term, and `8^(-i_0/3) = (log 1/h)^(-cA')` for the second one.)*

## 1. The formula with places on both sides
Let `x_0 < x_1 < ... < x_M` be places at distance `1/M`, `ξ_j = Z(x_j) - Z(x_(j-1))`, and `F` a function of `ξ = (ξ_1, ..., ξ_M)` with `|F|`, its first and its second derivatives at most 1.
**Lemma 1.** *With `σ² = 2|κ|`:* `E ξ_j F(ξ) = (σ²/M) E ∂_jF(ξ) + e`, `|e| <= C ( M²β + ε^(1/2) + h^c )`.
*Proof.* Let `Ψ` be `F` as a function of the heights `Z(x_i)`. It does not change when a constant is added, so `sum of ∂_iΨ = 0`. Take `x` between `x_(j-1) + ε` and `x_j - ε`. When the gluing place passes `x`, the places `x_i < x` have been passed and the others have not. This is the same for all these `x`, so the terms without a slab add up to `E (Z(x_j - ε) - Z(x_(j-1) + ε)) Ψ`, up to `C h^(1/3)`. What is left out at the two ends costs `Cε^(1/2)`.
On the other side stands `± sum over x of δ · sum over i of ν_(i,x)(∂_iΨ)`. The number `A^(i,x)` is the area in the plane `(q_(x_i), q_x)`. (Cmp') speaks about the plane `(q_(F_1), q_(F_2))` with `F_1 < F_2`. So for `x_i > x` the sign is the other one: the inner sum is `κ E ( sum over x_i < x of ∂_iΨ - sum over x_i > x of ∂_iΨ ) = -2κ E sum over x_i > x of ∂_iΨ`, up to `C M²β`. To raise all heights from `x_j` on changes `ξ_j` only: so the last sum is `∂_jF`. *The sign (the reader's way):* take for `F` a cut-off function of `Z(1) = ξ_1 + ... + ξ_M`. Then `∂_jF` is one constant on the main part, and the sum over `j` gives `E Z(1)F = ±σ² + (small)`, after division by this constant. The left side is at least `c/2`. So the sign is `+`, **and `σ² >= c/2` comes with it.** ∎

## 2. Near a Brownian motion
**Proposition 2.** *For large `N` the row on `[-C,C]` and a Brownian motion with variance rate `σ_N²` can be put on one space with* `E sup |Z - B| <= C (log N)^(-2)`.
*Proof.* Let `γ` be normal in `R^M` with independent entries of variance `σ²/M`. For a smooth `g` let `U = -∫ (P_t g - E g(γ)) dt`, `P_t` the Ornstein-Uhlenbeck semigroup. Then `(σ²/M)ΔU - ξ·∇U = g - E g(γ)`, and the derivatives of `U` of order `k` are at most those of `g`. Use Lemma 1 for each `F = ∂_jU`: `|E g(ξ) - E g(γ)| <= C M (M²β + ε^(1/2) + h^c)` times the largest derivative of `g` of order 1 to 3. For a `g` with Lipschitz constant 1 take first its mean over a normal variable of size `s`: this changes `g` by at most `s M^(1/2)`, and the derivatives are at most `C s^(-2)`. So the Wasserstein distance of `ξ` and `γ` is at most `s M^(1/2) + C M³ s^(-2)(β + ε^(1/2) + h^c)`. Let `M = (log N)^5`, `s = (log N)^(-12)`; then `b_1 >= 97` and `B >= 49` are enough (the reader's count): at most `(log N)^(-9)`, and partial sums cost a factor `M^(1/2)`. Between the places both processes move by at most `C_k M^(-1/2 + 1/k)` in the mean of the maximum: at most `(log N)^(-2)` for `k >= 10`. ∎

**Corollary (two halves).** *There are independent `X^-`, `X^+` with the law of `Z` and* `E sup over [-C,0] of |Z - X^-| + E sup over [0,C] of |Z - X^+| <= C (log N)^(-2)`.
*Proof.* The halves `B^-`, `B^+` of `B` are independent. Draw `X^-` from the law of `Z` given that the left half of its Brownian motion is `B^-`, and `X^+` in the same way from `B^+`, with nothing else in common. Then `X^-` and `Z` are both near `B^-` on the left. ∎

## 3. The variance converges, to a number that is not 0
**Proposition 3.** `Var Z(m)/m` *converges to a number `D` with* `0 < D < ∞`.
*Proof.* Let `D_m = Var Z(m)/m`. By Proposition 2 and the moments (Hölder) the variances over `[0,1]` and `[0,1/2]` in the units of `N` are `σ_N²` and `σ_N²/2`, up to `C(log N)^(-3/2)`. And `σ_N² >= c/2`, by Lemma 1. So `|D_(2m)/D_m - 1| <= C (log m)^(-3/2)`. **This is a relative error,** as the units are the row's own. So the product over `m = 2^n` converges to a number that is neither 0 nor infinite. For `m` between two powers of 2 use Proposition 2 once more. ∎

*So the condition `limsup Var Z(m)/m > 0` of Theorem 18.1 need not be assumed.* And now `s_N²/w_N` lies between two positive constants, so the Corollary is its condition (coupling with two independent halves), with `(log m)^(-2)` where `(log m)^(-1-δ)` is asked for.

## 4. The bend
**Theorem 4 (conditional).** *Let the assumptions above hold at `u`, for our rule, and Theorem 18.1 of the draft. Then `v''(u)` exists, is finite and not 0, `v'(u+s) = v'(u) + v''(u)s + o(s)` for both one-sided derivatives, and the unit `S(T)` that the bend defines is `(c+o(1))T^(1/3)`.* That the true fluctuation is a constant times `S(T)` is Theorem 1.1 there.
*The conditions of 18.1 are those of Theorem 1.1 of the draft, with two others in place of the Brownian limit (1.4):*

| condition | for our rule |
|---|---|
| order, constants, independent noise, comparison inside a cylinder | from the rule |
| (1.2) at `u`: `limsup G(r)/r^p = ∞` for some finite `p > 2` | every slope, `p = 4`: `v'(u-r) - v'(u+r) >= c r^(2+ε)` (`shrinking-edges-fluctuate-by-at-most-one-third`, part 3) |
| (1.3) moments of increments, for all slopes near `u` | every slope, `three-uniform-steps`, Section 1 |
| (1.6) maxima are kept, up to a small power | every slope, up to `(log N)^(3/2)`, Section 3 there |
| two independent halves, error `C m^(1/2)(log m)^(-1-δ)` | the Corollary, `δ = 1` |
| `limsup Var Z(m)/m > 0` | Proposition 3 |

**"Not 0" for `v''` rests on (1.2).** It is a weak bound for the bend from below, on one sequence of scales, no second derivative. *The first four rows are from a table of conditions that is not here and that the reader did not referee. They do not use (R1) to (R3); the bounds at slopes `u ± 1/S` are derived in the draft from these conditions.*
*Proof.* Theorem 18.1 of the draft. *Its idea:* let `A(T)` be half the mean of (growth at one place in the time `T`) × (increment of the row over a long interval)². This is how the speed answers to a change of the slope, to second order. The growth at the place in the middle hardly depends on the row far outside, and the growths at the ends hardly on the middle; with independent pieces of the row the mixed terms have mean 0. So `A(2T) = 2A(T)` up to a relative error `(log T)^(-1-δ')`. So `A(T)/T` converges, and `A(T)` is `S(T)³` up to a factor that goes to 1. ∎

## 5. What this gives, and what not
* **For `e = 0`** nothing that is not known.
* **Under the assumption of the plan** (`v''(u)` exists and is not 0) Theorem 4 says nothing new; Propositions 2 and 3 are then the content: a rate for the row, and that the variance converges.
* **At the chosen slopes** it would say more: *`v''` exists, is finite and not 0 at the chosen slopes*, which are dense. All other conditions are there; what is missing is (Cmp') with a rate. The finite-size form of the chain with the own price is written: tails, tubes, the modulus and near ties (`01-tubes-modulus-near-ties.md`), locality, the count, one slab and the density of one value on pages of their own, each read once. Joining and the product (`05-joining-meeting-product.md`) have been read by nobody, and the other rows are a list. All this stands on the plan with general prices; its steps are all written, but nobody has read its parts 1 to 3. So this is not a result.
* **It does not say that `v'' < 0` on a set of positive length.** The chosen slopes are dense, no more. And nothing about slopes that are not chosen.

## 6. What I am least sure of
1. **(1) with places on both sides.** Part 1 states it for places on the left, and says in one sentence that the right half works, too. The step with parallel kernels doesn't care about the sides; I have not gone through the loops again. *(The reader checked the use made of it here: right.)*
2. **(Cmp') for pairs at distance `ε`, a negative power of `log N`, and for functions of `(log N)^5` heights.** This moves the first level by a multiple of `log log N` and costs powers of `log N`. I have not followed each constant in part 4. *The reader sees no obstacle: `b_1`, then `A'`, then `A`, then `B`; followed in part 2 and in (i) of part 4, not constant by constant.*
3. **Theorem 1.1 of the draft,** which 18.1 uses and which I have not read in full.
