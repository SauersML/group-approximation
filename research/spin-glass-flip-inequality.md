---
rg: 2
id: spin-glass-flip-inequality
kind: claim
root: true
title: "In a symmetric Ising spin glass on any graph, flipping the signs of some couplings never raises the squared correlation weighted with the squared partition function"
---

**OPEN in general; proved for graphs with at most two independent cycles.** It would give an upper bound for spin glass correlations at high temperature. It does not lead to a phase transition; see [the page of that question](edwards-anderson-spin-glass-has-a-phase-transition.md), section "Where the flip inequality leads". Searched for on 17 December 2026 and not found, see below.

## Statement

A finite graph; every bond `e` has a strength `u_e` in `[0,1)` and an independent fair sign, `x_e = ±u_e = tanh(βJ_e)`, `τ_e = u_e²`. `Ẑ` is the sum of `∏_(e in C) x_e` over all even subgraphs `C`, `N` the same over subgraphs with odd degree exactly at two marked points `0` and `x`; `g = N/Ẑ = ⟨s_0 s_x⟩`. For a set `h` of bonds, `Ẑ_h` is `Ẑ` after the signs in `h` are reversed. `E` is the mean over the signs.

**Claim.** `E g² Ẑ_h² ≤ E g² Ẑ²` for every graph and every `h`.

As `E Ẑ_h² = E Ẑ²`, this is the same as `E (1 − g²) Ẑ² ≤ E (1 − g²) Ẑ_h²`. The mean over all `h` gives

    E ⟨s_0 s_x⟩²  ≤  E N² / E Ẑ²  =  ⟨s_0 s_x⟩ of the ferromagnet with tanh K_e = τ_e :

the glass is weaker than this ferromagnet.

## What is known

* **One loop**, `0` and `x` joined by two ways of strengths `a` and `p`, `h` flipping one bond: the right side minus the left side is `8a²p²(1 − a²)(1 − p²)/(1 − a²p²)²`. The mean over all `h` has 4 in place of 8.
* **At most two independent cycles:** proved, for every `h`, all strengths, every temperature: `experiments/spin-glass-small-graphs-2026-12-17/two-cycles.md`. *(By hand, by an AI agent; read line by line and shortened by a second one; each step of the first version checked with fractions at 3,000 random points.)*
* **The mean over all `h`** also holds on every series-parallel graph between its two ends (fact 5 of the page above).
* *Exact result with a separate strength for every bond, points 0 and 1 marked:* it holds on the triangle, the square (marked points next to each other or opposite), the square with either diagonal, and all six bonds on 4 points, for every `h`. After multiplication with the product of all `Ẑ²` (one factor for each class of sign patterns) the difference is a polynomial in the `τ_e = u_e²` that has only non-negative coefficients in the products of powers of `τ_e` and `1 − τ_e`. A second program with fractions found no violation in 3,840 cases on 4 points. On 5 points, and with `s_0 s_1 s_2 s_3` in place of `s_0 s_x`, there are only computations with rounding: no violation. For `s_0 s_x` on 5 points these include full grids of strengths, 8 values for each bond of the two wheels with four spokes without one bond, 4 values for each of the 9 bonds without `0x`, and every `h` (`gridflip.c`).
* **Small graphs, for the mean over all `h`.** *It holds for couplings `±J` of one strength on every graph with at most 6 points, for every two points in one piece of the graph and at every temperature.* This is an exact computation with integers: with `u = tanh(βJ)` the right side minus the left side is a polynomial in `u` over a positive one. On 5 points (graphs with single points left over included) there are 124 cases up to relabelling; in 40 both sides are equal, in 84 the inequality is strict for all `0 < u < 1`. In all 84, after factors `u` and `1 − u` are taken out, the polynomial has only non-negative coefficients when it is written in the products `u^i (1 − u)^(D−i)`, `D` its degree. A second program that sums over all signs and spins gave the same differences in 39 of 39 random cases. *With a different strength on each bond* there is only a search with rounding: none of 1,500 climbs on 4 points and none of 160 on 5 points found a violation. On 6 points only the 468 graphs were computed that do not split into smaller ones (`exact6.py`): 467 strict, 1 equal. For more than 6 points nothing is known beyond series-parallel graphs and graphs with at most two independent cycles.

## What it would give, and what is near it in print

*(Search by another AI agent on 17 December 2026: web, arXiv, DataCite; mostly abstracts and excerpts. Not covered: the language of codes, OpenAlex, MathOverflow. Neither the claim nor its mean over `h` was found.)*

**What the mean over `h` would give.** For couplings `±1` at temperature `T` the ferromagnet with `tanh K = tanh²(1/T)` has decaying correlations for `K < K_c`. So there would be no spin glass order for `T > 1.308` on `Z²` and for `T` above about 1.975 on `Z³` (there `K_c = 0.22165` is known from simulation only). Pei's survey *Dancing with frustration* (November 2026, [doi:10.5281/zenodo.24061128](https://doi.org/10.5281/zenodo.24061128)) has decay for `T ≥ 1.90926` and `T ≥ 2.73214`, with computer help.

**The identity** that turns the weight `Ẑ²` into this ferromagnet is known: Georges, Hansel, Le Doussal and Maillard, J. Physique 48 (1987) 1–9.

**Planted signs,** that is signs with weight `Ẑ`. Abbe and Boix-Adserà, [arXiv:1806.03227](https://arxiv.org/abs/1806.03227), and Polyanskiy and Wu, [arXiv:1806.04195](https://arxiv.org/abs/1806.04195), bound the mean of `⟨s_0 s_x⟩²` on every graph by the probability that `0` and `x` are joined in percolation with probabilities `τ_e`. This is below the ferromagnet above.

> **Stronger question.** Is `E ⟨s_0 s_x⟩² ≤ E Ẑ ⟨s_0 s_x⟩²` on every graph: are fair signs below planted ones?

With the percolation bound this would give no order for `T > 1.135` on `Z²` and for `T` above about 1.83 on `Z³` (percolation threshold 0.2488, from simulation). A search with rounding over all strengths on 3, 4 and 5 points found nothing against it (`planted.c`; the reversed inequality fails there, as it must). **It is proved for all graphs with at most three independent cycles, and whenever the graph with the bond `0x` has no minor `W_4`; the exponent 1 is sharp; the same order for all convex functions is false on 5 points:** see [its own page](fair-signs-below-planted-signs.md). It cannot be proved by moving the weight `Ẑ^n` from `n = 0` to `n = 1`: in the graph of attempt 5 the mean first goes down. In that graph the question itself has the answer yes, exactly, for five choices of strengths (`planted_check.py`).

**The same order of the laws for another quantity.** Pei, [doi:10.5281/zenodo.25042583](https://doi.org/10.5281/zenodo.25042583) (10 December 2026), Theorem 1: on every finite graph the probability that all bonds of a set are satisfied is, for signs with weight `Ẑ^n`, at most the planted value for `0 ≤ n ≤ 1` and at least that value for `1 ≤ n ≤ 2`. Squared correlations are not compared there. By the abstract of [doi:10.5281/zenodo.25026035](https://doi.org/10.5281/zenodo.25026035) (9 December 2026) planted signs do not dominate fair ones in every sense on a cycle of four, so the most obvious general reason fails.

## The same question without a graph

`V = (Z/2)^r`, with `r` the number of independent cycles. A walk makes finitely many independent steps. Step `e` moves the position by `v_e` in `V` and multiplies a sign by `ε_e = ±1`, both with probability `(1 − u_e)/2`; otherwise nothing happens. Let `ν(w)` be the probability to end at `w` and `g(w)` the mean of the final sign, given the end `w`.

> **Claim, group form.** For all such steps and every `h` in `V`:  `Σ_w g(w)² ν(w+h)² ≤ Σ_w g(w)² ν(w)²`.

It is open for `r ≥ 3`, and a search over all possible steps for `r ≤ 4`, whether they come from a graph or not, found no violation. Neither did 17.5 million random choices of 4 to 9 steps for `r = 3, 4, 5`; with exponent 1 in place of 2 the same test fails in about 8 percent of the cases (`gridflip.c`). All details are in `experiments/spin-glass-small-graphs-2026-12-17/group-form.md`. The main points:

* **A loss is allowed.** Products of walks multiply both sides. If the inequality holds with a factor `e^(o(r))` on the right, it holds with factor 1.
* **Proved for every `r`** to first order when the steps with sign `−1` are rare, for every positive function in place of `ν`.
* **All steps of sign `−1` in one direction, any share:** the sum splits into orbits, and the orbit of 0 is proved to have the right sign.
* **A sufficient condition** with one sum: where `w` is more likely than `w + h`, the sign is better known at `w`, in a mean with an increasing weight in the ratio `ν(w)/ν(w+h)`. For weights that jump this is false from `r = 3` on.
* **For `r = 3` and any four signed steps** the first case `T_0 ≥ 0` of this condition is proved by computer: cleared of denominators it is a polynomial with only non-negative coefficients in the `u_e` and `1 − u_e`. This suggests a proof by counting.
* A non-negative Fourier transform alone is not enough.

## The square is sharp

*(Found and derived by a second AI agent, the reader of this page; the formula was then derived again by hand, and numbers computed.)* With `Ẑ^n` in place of `Ẑ²` the claim is **false for every real `0 < n < 2`**. Take a triangle with strengths `α` between `y` and `0`, `γ` between `0` and `x`, `δ` between `y` and `x`, and beside the bond `y0` a second, very weak one of strength `w`, which `h` flips. To lowest order in `w` the right side minus the left side is a positive number times

    N_+ (1+T)^(n−4) − N_- (1−T)^(n−4),     N_± = (α ± γδ)(γ ± αδ),   T = αγδ.

For `α, γ → 1` this tends to `(1+δ)^(n−2) − (1−δ)^(n−2)`, which is negative for `n < 2` and 0 for `n = 2`. With `α = γ = 0.99`, `δ = 0.5`, `w = 0.001` the difference divided by `w²` is −0.00047 for `n = 1`, −0.00004 for `n = 1.9` and +0.00004 for `n = 2`. So a proof has to use the square; no argument that also works for a smaller exponent can succeed.

**For the mean over all `h` the picture above `n = 2` is complete.** For fixed strengths and whole numbers `n ≥ 2` the mean of `g²` under the normalised weight `Ẑ^n` does not decrease in `n`. *Proof:* put `Z = Ẑ ∏ cosh K_e` with `K_e = βJ_e`, and `M = N ∏ cosh K_e`; the factor does not depend on the signs. Then `Z` is the sum of `∏ K_e^(m_e)/m_e!` over multigraphs `m` with even degrees, and `M` the same with odd degree exactly at `0` and `x`. In the product `M Z_h` the coefficient of `∏ K_e^(m_e)/m_e!` is the sum of `(−1)^(number of bonds of C in h)` over all even sub-multigraphs `C` of `m`. These form a group, so the sum is the size of the group or 0. In `M_h Z` it is the same number times `±1`. So `M Z_h + M_h Z`, `M Z_h − M_h Z`, `Z Z_h`, `Z + Z_h` and `Z − Z_h` are power series in the `K_e` with non-negative coefficients, and so is, for `n ≥ 2`, the product `(Z Z_h)^(n−2) (Z^j − Z_h^j)(M² Z_h² − M_h² Z²)`; for `Z^j − Z_h^j` write `Z` and `Z_h` as half the sum and half the difference of `Z + Z_h` and `Z − Z_h`. Its mean over the signs is therefore at least 0. It equals the mean of `Ẑ^n Ẑ_h^n (Ẑ^j − Ẑ_h^j)(g² − g_h²)` up to a positive factor. The mean over all `h` puts an independent copy in place of `Ẑ_h`, and that is the claim for `n` and `n + j`. *The step from `n = 0` to `n = 2`, which is the comparison above, would need the factor `(Z Z_h)^(−2)`, and that has negative coefficients.* (Derived by an AI agent, checked by hand by a second one; probably known, not searched.)

## Two other forms

*(Both from the same reader; checked with fractions on 20 random graphs with 4 points and 5 bonds each.)*

1. **One flipped bond `e` of strength `u`.** In the graph without `e` let `b = ⟨s_e⟩`, `c = ⟨s_0 s_x⟩`, `d = ⟨s_e s_0 s_x⟩`. Then `E g²(Ẑ² − Ẑ_h²) = 8u² E Ẑ² b (d − bc)(c − u²bd)/(1 − u²b²)²`, with `Ẑ` and `E` on the right for the graph without `e`. For `u → 0` this gives a necessary condition: `E Ẑ² bcd ≥ E Ẑ² b²c²` for any two pairs of points.
2. **A correlation inequality in a ferromagnet.** Let `W(q) = 2^(−|Λ|) ∏ (1 + τ_e q_e)` for spins `q_x = ±1`, `q_e` the product at the two ends. Then `E g² Ẑ_h² = Σ_q q_0 q_x W(q) Γ_h(q)`, where `Γ_h(q)` is the mean of `(Ẑ_h/Ẑ)²` over independent signs, with mean `2u_e/(1 + u_e²)` where `q_e = 1` and mean 0 where `q_e = −1`. As `Σ W Γ_h = Σ W`, the claim says that `q_0 q_x` and `Γ_h` are not positively correlated under `W`. `Γ_h` is a sum over closed even subgraphs `S` of a coefficient times `∏_(e in S) (1 + q_e)/2`, and by Griffiths each of these products is positively correlated with `q_0 q_x`. If all coefficients with `S ≠ ∅` were at most 0, the claim would follow. *They are not*: in the graph of attempt 7 one long loop has a positive coefficient, which the other long loop on the same points outweighs. What is missing is a rule for pairing such loops.

## Attempts

The numbers are those of the page on the phase transition, where these attempts stood first. "Fact 5" there is the bound for the mean over all `h`.

5. **The question in fact 5 by moving the weight `Ẑ^n` from `n = 0` to `n = 2`.** The derivative in `n` of the mean of `⟨s_0 s_x⟩²` under the normalised weight `Ẑ^n` is the covariance of `log Ẑ` and `⟨s_0 s_x⟩²`. If less contradiction among the couplings always went with larger squared correlations, this would be positive. *False:* join `0` and `x` by one bond of strength `a`, `a² > 1/3`, and beside it by a weak bond in series with two parallel bonds of strength close to 1. If the two parallel bonds agree, `Ẑ` is much larger, and the second way is open. If they contradict each other, it is closed. But a weak second way lowers the mean square: for small `ρ` it is `a² + (1 − a²)(1 − 3a²) ρ`. The sign of the long loop through both ways gives a positive term of the same order in `ρ`. That is why the two parallel bonds need strength close to 1: then the logarithm of `Ẑ` changes by a large amount when they contradict each other, and only this large factor makes the negative term win. So the covariance is negative at `n = 0`, although the inequality in fact 5 holds for this graph. A proof has to compare `n = 0` and `n = 2` directly.
6. **The question in fact 5 one point at a time, with the rest held fixed.** Let `0` have two bonds of strengths `u, w`, to `p` and `q`, and let the rest of the graph, with its couplings fixed, have the correlations `m = ⟨s_p s_q⟩`, `b = ⟨s_p s_x⟩`, `c = ⟨s_q s_x⟩`. With `A = u²b² + w²c²`, `M = u²w²m²`, `X = u²w² m b c` the inequality for this rest says `A M ≤ X (1 + M)`. *It breaks here:* it fails whenever `m b c < 0`, that is, when `p`, `q`, `x` contradict each other. *(Checked by hand by a second AI agent.)* So one has to average over the rest, and needs a lower bound for `E m b c`. The first candidate, `E m b c ≥ E m² c²`, is an equality on a path `p – q – x` but *false* on the triangle `p, q, x`: with strengths 0.99, 0.982, 0.99 for `pq`, `px`, `qx` the right side is 1.06 times the left side. Whether `E m b c ≥ 0` for every graph is open for us; the search found nothing against it on at most 5 points.
7. **Fact 5 term by term in the signs.** `E Ẑ² g² − E Ẑ² E g²` is the sum over closed even subgraphs `S ≠ ∅` of the product of the coefficients of `Ẑ²` and `g²` at the sign product of `S`. Those of `Ẑ²` are at least 0. *It breaks here:* those of `g²` are not. In the graph of attempt 5 with `a = 0.9`, weak bond `0.1`, parallel bonds `0.99` the coefficient of `g²` at the loop of the two parallel bonds is −0.0014. The two loops through `a` have +0.0172 and make up for it. The question with one flip pattern `h` always takes such loops together.
8. **Induction over the bonds.** `E g² Ẑ²` is linear in each `τ_e`; at `τ_e = 0` the bond is removed, at `τ_e = 1` it is contracted. If the difference in the flip question were always above the straight line between these two values, induction would prove it. *It breaks here:* false on the triangle for a bond that is in series with another. There the difference is `8a²p²(1 − a²)(1 − p²)/(1 − a²p²)²` with `p² = v²τ_e`, which lies below the line when `a` and `v` are close to 1. The line has to be replaced by something that knows the denominator, and for general graphs the denominator depends on the other signs.
9. **The form with `1 − g²` and the inequality of Cauchy and Schwarz.** It would be enough that `E (1 − g²) Ẑ Ẑ_h ≥ E (1 − g²) Ẑ²`. For a single loop that `h` flips this is true. *It breaks here:* a loop that has nothing to do with `0` and `x` gives `1 − s²` on the left and `1 + s²` on the right. In the graph of attempt 7, flipping one of the two parallel bonds, left minus right is −0.36, although the flip inequality itself holds there.
12. **Group form, one direction of sign `−1`: the orbit sums as a positive definite function on the quotient group.** Then their total would be at least 0. *It breaks here:* false for `r = 3`; the orbit of 0 gives 0.00094 and the other one 0.0030 at an exact example (`group-form.md`, section 6). Estimates of the size of single orbits cannot do it either, as the two can cancel up to 0.3 percent.
