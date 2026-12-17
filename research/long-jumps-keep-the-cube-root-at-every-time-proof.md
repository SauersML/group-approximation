---
rg: 2
id: long-jumps-keep-the-cube-root-at-every-time-proof
kind: route
title: "Proof: long jumps are jumps by one plus loops, and the variance pays for the energy of its own prediction"
target: long-jumps-keep-the-cube-root-at-every-time
requires: []
---

*17 December 2026, one AI agent, by hand. Readers: see the review pages that name the hash of this file. The way of proof is that of `reversible-moves-keep-the-cube-root`; reversibility is replaced by the weaker property (2) below.*

**What I am least sure of.** Lemma 2, backwards in time: there a flip is paid for by exchanges that may go against the allowed direction. Differentiation in the time in infinite volume is used without details; rates and ranges are bounded.

## 1. Long jumps are jumps by one plus loops

Divide all rates by `d` and multiply the time by `d`; so let `d = 1`, and write `T` for the time. Let `R` be the generator for the rates `p`, `L` the one for jumps by `+1` at rate 1 (every local minimum of `h` rises by 2 at rate 1), and `S` the one that flips every local extremum at rate 1.

Put `q(v) = p(v) + 1(v = -1)`. The mean of `q` is 0, so `q` is a sum, with positive weights, of laws on two points `a > 0 > -b` with mean 0. For such a law start at 0, go `a` to the right from every place below `b`, and `b` to the left from every other place. This visits `0, g, 2g, ..., a+b-g` once each, `g = gcd(a,b)`, and returns: a loop `x_0, x_1, ..., x_l = x_0` of different places. Let `M_γ` be the move in which a particle at `x_i` jumps to `x_(i+1)` at rate 1, if this is empty, for a loop `γ`. Then exclusion with the rates `q` is the sum of `w_γ M_γ` over the shifts of finitely many loops, `w_γ > 0`. It is also `R` plus the jumps by `-1` at rate 1, which are `S - L`. So

    R = L + V,       V = sum_γ w_γ M_γ - S.                                                     (1)

Loops were used in this way by S. R. S. Varadhan (Ann. Inst. H. Poincaré Probab. Statist. 31 (1995), 273-285, Section 5), who refers to the dissertation of L. Xu for the proof of the decomposition. The bound for `V_j` used for (3) is, window by window, the estimate of Lemma 5.2 there; by Section 6 there, Xu derived and used the basic estimate of this kind.

`V` is a sum of local pieces `V_j`: one loop with its weight, or minus the flip at one place. Each lives in a *window*, a set of at most `m` neighbouring places with the heights at its ends kept. Given the heights outside, all paths in the window have the same weight in equilibrium, for every `ρ`. And

    in every V_j all rows and all columns sum to 0.                                              (2)

For the flip this is clear, as it is symmetric. For a loop the rates out of a path are the number of `i` with `x_i` full and `x_(i+1)` empty; the rates into it are the number of `i` with `x_i` empty and `x_(i+1)` full. Around a loop these two numbers are equal.

*Flips from long jumps.* The jumps with `p(v) > 0` generate `Z`. So the exchange of two neighbouring steps, a flip, is a chain of a bounded number of exchanges of steps at such distances `|v|`, inside a bounded set. Each exchange of a full and an empty place at distance `|v|` is an allowed jump in one of its two directions.

## 2. The difference of the variances

All means are in equilibrium. For a function `F` of the edge let `D_y F` be `F(h with y up) - F(h with y down)` if `y` is a local extremum of `h`, and 0 otherwise. Let `A` and `B` be finite sums of heights, with equally many terms, `A = sum_i h(a_i)` and `B = sum_i h(b_i)`. Put

* `G_s(h)` = the mean of `A(h_s)` for the rule `L` from `h`;
* `F_r(h)` = the mean of `B(h_r)` for `R` run backwards from `h`. Backwards the rates are `p(-v)`.

Let `W_R` be the variance of `A(h_T) - B(h_0)` for `R`, and `W_L` the same for `L`.

**Lemma 1.** `W_R - W_L = 2 ∫_0^T sum_j E[ - F_(T-s) V_j G_s ] ds`.
*Proof.* Run `R` up to the time `T-s` and then `L` for the time `s`, and differentiate the second moment of `A(h_T) - B(h_0)` in `s`. At the time `T-s` the law is the equilibrium. Let `H_s(h)` be the mean of `A(h_s)^2` for `L` from `h`. Then the derivative is minus the sum over `j` of the mean of `V_j H_s - 2 F_(T-s) V_j G_s`; here `F` stands in front, because it belongs to what happened before. For each `j` first shift the whole path by one number, so that its height is 0 at a place next to the window of `V_j`; the moves do not see the shift, and it does not change `A(h_T) - B(h_0)`. Given what is outside the window all paths in it have the same weight, so by (2) the mean of `V_j H_s` is 0. The means of `A(h_T) - B(h_0)` are equal for the same reason. ∎

By (2) constants may be subtracted from `F` and `G` in each window. So `|E[F V_j G]| <= C E[osc F · osc G]`, `osc` the oscillation over the paths in the window. Any two of these paths are joined by at most `m^2` flips, and at most `2^(m+1)` paths share the same weight; so `E[(osc F)^2] <= C sum over y in the window of E (D_y F)^2`. With Cauchy and Schwarz

    |W_R - W_L| <= C ( ∫_0^T sum_y E (D_y F_r)^2 dr )^(1/2) ( ∫_0^T sum_y E (D_y G_s)^2 ds )^(1/2).      (3)

**Lemma 2 (the variance pays).** The second integral in (3) is at most `C W_L`, the first one at most `C W_R`.
*Proof.* Given `h_0`, the variance of `A(h_T)` under `L` is the integral over the time of the mean of the sum over all moves of rate times the square of the change of the prediction `G`. The minima rise at rate 1, and they carry half of `sum_y E (D_y G_s)^2`. So the second integral is at most twice the mean of `Var(A(h_T) | h_0)`, and this is at most `W_L`, because `B(h_0)` is a function of `h_0`.
In the same way, backwards from the time `T`, the mean of the sum of rate times square of the change of `F_r`, integrated over the time, is at most `W_R`. The rates are those of the jumps by `-v` with `p(v) > 0`. By Section 1 a flip is a chain of a bounded number of such exchanges, each of them an allowed jump forwards or backwards. The direction plays no role, because both ends of an exchange have the same weight and the square is the same. Each exchange serves boundedly many flips. So `sum_y E (D_y F_r)^2` is at most a constant times the energy. ∎

So `|W_R - W_L| <= C (W_R W_L)^(1/2)`, and

    W_L / C' <= W_R <= C' W_L,       C' depends on p only.                                       (4)

For `A = h(z)`, `B = h(0)` this is the first claim of the theorem. ∎

## 3. The second class particle

Let `n` be the largest integer that is at most `uT`, and `J_z = h_T(z) - h_0(z-n)`. For `R` let `V(z) = Var(h_T(z) - h_0(0))`. From `2 Cov(a-b, a'-b') = Var(a-b') + Var(b-a') - Var(a-a') - Var(b-b')`, and because the steps at one time are independent with variance `1-u^2`,

    Cov(J_z, J_z') = c(z-z'),       c(r) = ( V(n+r) + V(n-r) )/2 - (1-u^2)|r|.

Two copies of the process that differ at one place at the start differ at one place for ever, if they use the same clocks: this is the second class particle. It follows that `V(z) = (1-u^2) E|Z_T - z|`; this is Theorem 2.1 of M. Balázs and T. Seppäläinen, arXiv:0806.0829, where bounded jumps are allowed. With `Y = Z_T - n` this gives

    c(r) = (1-u^2) E( |Y| - |r| )^+ >= 0,       sum over r of c(r) = (1-u^2) E Y^2.

So for `N` neighbouring places `z`

    (1/N) Var( sum of the J_z ) = sum_r ( 1 - |r|/N )^+ c(r)  ->  (1-u^2) E Y^2       (N -> infinity).

The same holds for `L`, with the same `n`, since both processes have drift 1. The sum of the `J_z` is `A(h_T) - B(h_0)` with `A` and `B` as in Section 2. So (4) holds for these variances with a constant that does not depend on `N`. Divide by `N` and let `N -> infinity`: this is the second claim of the theorem. ∎

## 4. The corollary

*Large times.* By the papers named on the claim page there is `T_0` such that for `T >= T_0` the variance of the totally asymmetric process at the place `n` is of order `T^(2/3)` and the mean of `(Z_T - uT)^2` of order `T^(4/3)`. Since `E Z_T = uT` for both processes, `E(Z_T - n)^2 = E(Z_T - uT)^2 + (uT-n)^2`, and the last term is at most 1. So it does not matter if `T_0` is large, and the theorem gives the same orders for `R`.

*The times between.* The corollary speaks of `t >= 1`, that is, `T >= d`. So there remain the `T` in `[d, T_0]`. For these `Z_T` is 0 with a probability of at least some `c > 0`, because it may not have jumped at all, and it is not 0 with a probability of at least `c`, because it may have jumped exactly once. So `E|Z_T - n| >= c`, and the variance of `Z_T` is bounded below. The second moments are bounded above, because `Z` jumps at a bounded rate and by bounded lengths. As `V(n) = (1-u^2) E|Z_T - n|`, the variance of the height is bounded on both sides too. ∎
