---
rg: 2
id: few-people-kept-infected-make-an-epidemic-certain-proof
kind: route
title: "On its way down the expected share passes many levels, and each level costs a constant amount of variation unless one vertex could lift the share far above it; keep such a vertex infected and repeat"
target: few-people-kept-infected-make-an-epidemic-certain
requires: [epidemics-without-fast-spreaders-have-a-sharp-threshold]
---

Setting and notation are those of the claim page. Nothing is assumed about the weights or rates, and symmetry is not used. "Step 1 of Theorem A" is step 1 on `epidemics-without-fast-spreaders-proof`.

`C_x(u)` is the set infected at time `u` if at time 0 only `x` is infected, there is no outside infection, and nobody is kept infected.

## 1. One vertex that helps

Fix `b` and a set `Z` (perhaps empty) that is kept infected. Let `0 < δ ≤ 1` and `Φ = min(S^Z/δ, 1)`. Let `I_s` be the infected set at time `s`, `F_s` the information up to time `s`, and `N_s = E[Φ | F_s] = h_s(I_s)`. As in step 1 of Theorem A, `N` is a bounded martingale that is smooth between events, so for `s < s'`

`E N_(s')² - E N_s² = E Σ_(events in (s,s']) (ΔN)²`. **(1)**

For a vertex `x` and `u ≥ 0` let `p_x(u) = E min(|C_x(u)|/(nδ), 1)`. In the graphical construction the set at time 0 from `J ∪ {x}` at time `s` is the union of the set from `J` and a copy of `C_x(|s|)`. (Infection paths from `x` that pass through `Z` do no harm: what they reach after `Z` is infected from `Z` anyway.) The function `min(·,1)` is subadditive and increasing. Hence

`h_s(J ∪ {x}) - h_s(J) ≤ p_x(|s|)` and `h_s(J ∪ {x}) ≥ p_x(|s|)`. **(2)**

**Lemma D.** Let `0 < c, φ ≤ 1 ≤ C`. There are `a_*, o > 0`, which depend on `c, φ, C` only, such that the following holds. Suppose that

- (i) `P(Φ ≤ o) ≥ c`,
- (ii) `P(o < Φ < 1 - o) ≤ o`,
- (iii) `E Σ |ΔN| ≤ C` (sum over all events in `[-T,0]`),
- (iv) `E Φ ≥ φ`.

Then there are a vertex `x` and a time `s` with `p_x(|s|) ≥ a_*` and `P(N_s ≤ p_x(|s|)/2) ≥ c/8`. If `x` is made infected at time `s`, the mean of `Φ` grows by at least `g = a_* c/16`. The same holds if `x` is kept infected all the time. (So `x` is not in `Z`, since otherwise nothing would be gained.)

*Proof.* Put `κ = c/(32C)`, `h_i = φ (κ/8)^i`, `a_i = κ h_i = 8 h_(i+1)`. Let `m` be a whole number larger than `64C/c + 1`, `a_* = a_m` and `o = c h_m/50`. Suppose that the claim is false. Then:

(*) *If `P(N_s ≤ a_i/2) ≥ c/8` for some `s` and `i ≤ m`, then `p_x(|s|) < a_i` for all `x`, and so by (2) every jump of `N` at time `s` is smaller than `a_i`.*

(If `p_x(|s|) ≥ a_i`, then `x` and `s` are as claimed, since `a_i ≥ a_m`.)

*The times.* For `h ≤ φ` let `s_h` be the infimum of all `s` in `[-T,0]` with `P(N_s ≤ h/2) ≥ c/2`. By (i) and `o ≤ h_m/2`, `s = 0` belongs to them for each `h = h_i`, `i ≤ m`. No event happens at a fixed time, so `N` is almost surely continuous at `s_h`. Therefore

`P(N_(s_h) ≤ h/2) ≥ c/2` and `P(N_(s_h) < h/2) ≤ c/2`. **(3)**

(The first by taking limits from the right, for a closed set; the second from the left, for an open set. The case `s_h = -T` is impossible, since `N_(-T) = E Φ ≥ φ ≥ h` contradicts the first bound.) Clearly `s_(h_0) ≤ s_(h_1) ≤ ... ≤ s_(h_m)`; write `s_i = s_(h_i)`.

*After `s_i` the martingale stays low with positive probability.* For `s ≥ s_i`, by (3) and Markov's inequality for the nonnegative martingale `N`, `P(N_s ≤ h_i) ≥ (c/2)(1/2) = c/4`. As `h_i = a_(i-1)/8`, (*) says for `1 ≤ i ≤ m`:

all jumps after time `s_i` are smaller than `a_(i-1) = 8 h_i`. **(4)**

*The variance that is left at `s_i`.* Let `V(s) = E Φ² - E N_s²`. By (ii), `E(Φ - Φ²) ≤ 2o`. So `V(s) ≥ E N_s(1 - N_s) - 2o`. By (i), (3) and the martingale property

`E N_(s_i)(1 - N_(s_i)) ≥ (h_i/2) E[1 - Φ ; N_(s_i) ≥ h_i/2] ≥ (h_i/2)(1 - o)(c - c/2)`,

hence `V(s_i) ≥ c h_i/5`, by the choice of `o`. On the other hand, by (1), (4) and (iii), `V(s_(i+1)) ≤ a_i C = c h_i/32` for `i ≤ m-1`.

*Each step costs a constant amount of variation.* Let `t_i` be the mean of `Σ |ΔN|` over the events in `(s_i, s_(i+1)]`. By (1) and (4), for `1 ≤ i ≤ m-1`,

`c h_i/8 ≤ V(s_i) - V(s_(i+1)) ≤ 8 h_i t_i`.

So `t_i ≥ c/64`. The intervals are disjoint, so `(m-1) c/64 ≤ C` by (iii). This contradicts the choice of `m`.

*The gain.* For `x, s` as in the claim and `a = p_x(|s|)`, by (2) `E[h_s(I_s ∪ {x}) - h_s(I_s)] ≥ E (a - N_s)_+ ≥ (a/2)(c/8)`. To keep `x` infected all the time gives at least as much. ∎

## 2. Proof of the theorem

We may take `A ≥ 1`. Let `C = 8A`, and let `o` and `g` be the constants of Lemma D for `c = ζ`, `φ`, `C`. Let `K = 2⌈1/g⌉ + 2` and let `J` be a whole number with `J ≥ 4K/o²`. Put `δ_1 = 1`, `δ_(j+1) = o δ_j`, `Φ_j(S) = min(S/δ_j, 1)`, and

`P_(k,j)(b) = max_(|Z| ≤ k) E_b Φ_j(S^Z)`, `0 ≤ k ≤ K`, `1 ≤ j ≤ J+1`.

These numbers lie in `[φ,1]` (since `Φ_j(S) ≥ S`) and are nondecreasing in `b`, `k` and `j`. Let `Z_(k,j)` be a set for which the maximum is reached.

*Which `j` are good.* If `o < Φ_j < 1 - o`, then `S > δ_(j+1)`, so `Φ_(j+1) = 1` and `Φ_(j+1) - Φ_j > o`. For `Z = Z_(k,j)` therefore `P(o < Φ_j < 1-o) ≤ (P_(k,j+1) - P_(k,j))/o`. The sum over `j` of the differences is at most 1. So for each `k` condition (ii) fails for at most `1/o²` values of `j`, and for at least three quarters of all `j ≤ J` it holds for all `k < K`.

*Which `b` are good.* As `P_(k,j)` is nondecreasing with values in `[0,1]`, the integral over `db/b` of `b P'_(k,j)` is at most 1. So outside a set of size `1/A` the mean of `b P'_(k,j)(b)` over all `k < K`, `j ≤ J` is at most `A`. Fix such a `b`, an inner point of `[1,B]` at which all derivatives exist; this leaves out only a set of size 0. For at least half of the `j` the mean over `k` is at most `2A`. So there is a `j` that is good in both respects, and for it at least half of the `k < K` have `b P'_(k,j) ≤ 4A`.

*Condition (iii).* For such a `k` and `Z = Z_(k,j)`: the function `E Φ_j(S^Z)` of the parameter is at most `P_(k,j)` everywhere and equal to it at `b`, so its derivative there is the same. Step 1 of Theorem A works for `Φ_j(S^Z)`: the arrows out of `Z` are infections from outside at rates proportional to `b`, and the mean grows with `T`. It gives `E Σ|ΔN| ≤ 2 b (d/db) E_b Φ_j(S^Z) ≤ 8A = C`.

*End.* Suppose that `P(S^Z ≤ δ_(j+1)) ≥ ζ` for `Z = Z_(k,j)` and all these `k`. Then (i) holds, and Lemma D gives `P_(k+1,j) ≥ P_(k,j) + g` for at least `K/2 > 1/g` values of `k`. This is impossible, since `P_(K,j) ≤ 1`. So for one of these `k` we have `P(S^Z ≤ δ_(j+1)) < ζ`. Take `δ_* = δ_(J+1)`. ∎
