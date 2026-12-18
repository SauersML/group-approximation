---
rg: 2
id: fair-signs-below-planted-signs
kind: claim
root: true
title: "In a symmetric Ising spin glass on any graph, correlations are weaker for fair signs than for planted signs"
---

**OPEN in general; proved for all graphs with at most three independent cycles, and whenever the graph together with the bond `0x` has no minor `W_4`** (wheel with four spokes), for example for all bonds on 4 points. The proof without a wheel gives more than the claim, and this stronger form is false on the wheel without a rim bond. The proof for three cycles is partly by computer. It would give upper bounds for the temperature below which spin glass order is possible. It gives no transition. *(Searched for by itself on 18 December 2026 and not found, see "What is near it in print".)*

## Statement

Notation of [the flip inequality](spin-glass-flip-inequality.md): a finite graph, strengths `u_e` in `[0,1)`, independent fair signs, `Ẑ` with mean 1, `g = ⟨s_0 s_x⟩`, `τ_e = u_e²`. *Planted* signs have the weight `Ẑ`: they come from fair spins `σ`, each sign being right for `σ` with probability `(1 + u_e)/2`.

> **Question.** Is `E g² ≤ E Ẑ g²` for every graph?

**The convex order** is the stronger form `E φ(|g|) ≤ E Ẑ φ(|g|)` for every increasing convex function `φ` on `[0,1]`. It is true for some graphs and false for others, see below.

**What it would give.** For planted signs the mean of `g²` is at most the probability that `0` and `x` are joined in percolation with probabilities `τ_e`, on every graph: Abbe and Boix-Adserà, [arXiv:1806.03227](https://arxiv.org/abs/1806.03227), and Polyanskiy and Wu, [arXiv:1806.04195](https://arxiv.org/abs/1806.04195) *(as reported by another AI agent from abstracts and excerpts)*. The same bound would hold for fair signs. For couplings `±1` this excludes spin glass order for `T > 1.135` on `Z²` and for `T` above about 1.83 on `Z³`.

**The same question for independent signs.** Let `P` be the law of independent signs `y_e` with means `u_e`, and `g(y) = ⟨s_0 s_x⟩` for the signs `y`. Then `E Ẑ g² = E_P g` and `E g² = E_P (g/Ẑ)`. So the question is whether `g` and `1/Ẑ` have covariance at most 0 under `P`. *(Turn all signs by a spin configuration drawn from the Gibbs law.)*

## What is near it in print

*(Search by an AI agent on 18 December 2026: web, arXiv, Zenodo, the title lists of Hexagon and OpenAI. The six papers marked + were read through by a program that answers questions, not by us line by line. Not covered: OpenAlex, MathOverflow, books.)* Planted signs are the "Nishimori line" of physics. Nobody was found who compares the mean of `⟨s_0 s_x⟩²` for fair and for planted signs.

* **The energy of one bond** is compared: Kitatani, Nishimori and Aoki, [arXiv:cond-mat/0703199](https://arxiv.org/abs/cond-mat/0703199) +. For fair signs the mean of `ε_e ⟨s_e⟩` is at most `u_e`, its value for planted signs. For two bonds: Okuyama and Ohzeki, [arXiv:2004.05832](https://arxiv.org/abs/2004.05832) +, Theorem 3.2. These are the cases of one and two bonds in attempt 17.
* **All bonds of a set satisfied:** Pei, [doi:10.5281/zenodo.25042583](https://doi.org/10.5281/zenodo.25042583), Theorem 1, see attempt 20.
* **Inequalities of Griffiths for planted signs only:** Morita, Nishimori and Contucci, [arXiv:cond-mat/0403625](https://arxiv.org/abs/cond-mat/0403625); Kitatani, [arXiv:0811.0423](https://arxiv.org/abs/0811.0423) +. More bonds give larger correlations there. Fair signs do not occur.
* **Fair signs only:** Contucci and Lebowitz, [arXiv:cond-mat/0612371](https://arxiv.org/abs/cond-mat/0612371) +; Contucci, Unguendoli and Vernia, [arXiv:0804.3691](https://arxiv.org/abs/0804.3691) +: the energy of one bond is not monotone in the strength of another one.
* **Another temperature, the same signs:** Nishimori, [arXiv:cond-mat/0206438](https://arxiv.org/abs/cond-mat/0206438) +.

## What is proved

* **Graphs without a wheel.** The convex order holds if the graph with the bond `0x` added has no minor `W_4`. Proof: `experiments/spin-glass-small-graphs-2026-12-17/bridge.md`. *(By hand, by an AI agent; read line by line and found correct by a second one.)* It has two parts. *Substitution:* if the statement holds for a graph at all strengths, it still holds after bonds are replaced by pieces with two ends for which it holds. *The bridge:* it holds for the square with one diagonal between two opposite corners.
* **The convex order stops there.** It is false for the wheel with four spokes without one rim bond, `0` and `x` being the ends of the missing bond (attempt 19). For the wheel without a spoke no violation was found.
* **At most three independent cycles.** The claim itself holds. Proof: `experiments/spin-glass-small-graphs-2026-12-17/three-cycles.md`. *(By an AI agent; not yet read by a second one.)* Five graphs are done by computer, exactly and for all strengths at once: the wheel, the prism and `K_(3,3)`, each without one bond. After multiplication with all `Ẑ²` the difference is a polynomial with only non-negative coefficients in the products of powers of `u_e²` and `1 − u_e²`. All other graphs follow by substitution.
* **So a counterexample to the claim** has at least 5 points and at least four independent cycles. It is not shown that a smallest one is 3-connected together with the bond `0x`: for pieces side by side the claim for the pieces is not enough (path 2).
* **The base case** is the next section: graphs that are series-parallel with `0` and `x` as the two ends.

## Proof for graphs that are series-parallel with 0 and x as the two ends

Build the graph from single bonds by joining pieces in series and in parallel; `0` and `x` are its two ends. The convex order holds, by induction. For a single bond `|g| = u` and there is nothing to show. Let two pieces have correlations `a, b` and sums `Ẑ_1, Ẑ_2`. The laws of `a` and `b` are symmetric and independent, also given `|a|, |b|, Ẑ_1, Ẑ_2`: flip the signs of all bonds of one piece at the point `0`.

*In series* `|g| = |a||b|` and `Ẑ = Ẑ_1 Ẑ_2`. For fixed `|b|` the function `φ(|a||b|)` is increasing and convex in `|a|`. So the weight `Ẑ_1` may be put in, and then `Ẑ_2`.

*In parallel* `g = (a + b)/(1 + ab)` and `Ẑ = Ẑ_1 Ẑ_2 (1 + ab)`. Write `α = |a|`, `β = |b|` and

    H(α,β) = ½ (1 + αβ) φ( (α+β)/(1+αβ) )  +  ½ (1 − αβ) φ( |α−β|/(1−αβ) ).

* `E Ẑ φ(|g|) = E Ẑ_1 Ẑ_2 H(α,β)`.
* For fixed `β`, `H` is convex in `α`: the function `(z, y) ↦ z φ(|y|/z)` is convex for `z > 0`, and `1 ± αβ`, `α ± β` are affine in `α`. The formula also makes sense for negative `α`, is convex there and does not change under `α ↦ −α`. So `H` increases on `[0,1)`.
* By the induction hypothesis for the first piece, then for the second, `E Ẑ_1 Ẑ_2 H(α,β) ≥ E H(α,β)`.
* `(α+β)/(1+αβ) ≥ |α−β|/(1−αβ)`, so moving weight from the second value to the first raises the mean: `H(α,β) ≥ ½ φ( (α+β)/(1+αβ) ) + ½ φ( |α−β|/(1−αβ) )`, and the mean of the right side is `E φ(|g|)`. ∎

*(By hand, by an AI agent; read by a second one and found correct.)*

## The exponent 1 is sharp

With `Ẑ^n` in place of `Ẑ`, that is with `E Ẑ^n g² / E Ẑ^n`, the statement is **false for every `0 < n < 1`**. Take a bond of strength `a` between `0` and `x`, and beside it a way made of a weak bond `ρ` and `k` double bonds in series, each double bond made of two bonds of strength `p`. Let `p → 1`. For fair signs the way is open with probability `2^(−k)`; with the weight `Ẑ^n` it is open with probability close to 1. An open way changes the mean of `g²` by `(1 − a²)(1 − 3a²)ρ²` to lowest order for fair signs, and by `(1 − a²)(1 − (3 − 2n)a²)ρ²` with the weight. For `a → 1` the comparison becomes `−2(1 − n) ≥ −2 · 2^(−k)`, that is `n ≥ 1 − 2^(−k)`. *(Computed for `k = 1, …, 5` at `0.02` below and above this value: the sign changes each time, `convex.c`.)*

So moving the weight slowly from fair to planted cannot work, and neither can an argument that also covers a smaller exponent.

## Evidence for general graphs

On 3 and 4 points the claim is proved, see above. On 5 points it was computed with rounding on full grids of strengths: 8 values for each bond of the wheel without a spoke and of the wheel without a rim bond (2,097,152 choices each), 4 values for each of the 9 bonds without `0x` (262,144 choices). The mean of `|g|^q` was never smaller for planted signs, for `q = 1, 1.5, 2, 3, 4, 6` (`grid.c`). The question with `g²` holds exactly at five points of a graph with a double bond (`planted_check.py`).

*Searches that climb are weak evidence here:* one of them (`convex.c`) found nothing against the convex order on 5 points, and another one nothing against attempt 17. Both are false.

A warning: by the abstract of Pei, [doi:10.5281/zenodo.25026035](https://doi.org/10.5281/zenodo.25026035) (9 December 2026), planted signs do not dominate fair ones for some other quantities on a cycle of four. So the proof has to use that `g` belongs to two points.

## Paths

1. **One more bond at a time.** Let `Ẑ', b, c, d` be the sum and the correlations `⟨s_e⟩, ⟨s_0 s_x⟩, ⟨s_e s_0 s_x⟩` without the bond `e`. Replacing its fair sign by the planted one, when all others are planted, changes the mean of `g²` by `2u² E Ẑ' b (d − bc)(c − u²bd)/(1 − u²b²)²`. This is the formula of the flip inequality with `Ẑ'` in place of `Ẑ'²`. *It can be negative for a single bond:* the inequality for each flip pattern is false for exponents below 2. So the bonds have to be taken in a good order, or all together. *Killed if* for some graph every order has a negative step.
2. **Even powers in place of convex functions.** Put in one bond `e` of strength `u` with its planted sign. With `b, c, d` as in path 1, the mean of `g²` over this sign, with its weight, is `Ẑ' (c² + u² (d − bc)²/(1 − u²b²))`. This is a power series in `u²` with coefficients `≥ 0`. So if the claim holds for a graph, it still holds after bonds are replaced by pieces with two ends for which `E g^(2j) ≤ E Ẑ g^(2j)` for all `j ≥ 1`. *Next step:* prove these inequalities for the wheel without a rim bond, where the convex order fails; `j = 1` is done. *Killed by* one graph on which an even power fails.

3. **A count.** In all five graphs done by computer every coefficient is non-negative, as for the flip inequality on 4 points. If this holds for every graph, the coefficients should count something. *Next step:* find what they count for a single loop, where the difference is a short polynomial, and then for two. *Killed by* one graph with a negative coefficient, which would not refute the claim.

## Attempts

The numbers continue those of [the page on the phase transition](edwards-anderson-spin-glass-has-a-phase-transition.md).

16. **The statement for signs that are uniform on a subgroup.** The star step leads to signs with some products fixed to `+`. The natural general statement would be: `E g² · E Ẑ ≤ E Ẑ g²` for signs uniform on any subgroup of `{±1}^E` that contains all flips at single points. *It breaks here:* **false**, already on a series-parallel graph. Take a bond of strength `1/2` between `0` and `x`, a bond of strength `1/10` between `0` and `y`, and five bonds of strength `1/2` between `y` and `x`; the signs are uniform on the patterns whose product over all seven bonds is `+`. Then the fair mean of `g²` is 0.25729 and the planted one 0.25616 (exact, `five_bonds.py`). With all signs fair the statement is true for this graph. So a proof that sums out points has to use more than the group: the fixed products there belong to triangles.
17. **One statement for `g` with its sign.** Let `S` be a set of bonds and `ε_S` the product of their signs. If the mean of `ε_S ⟨s_S⟩` over fair signs were always at most its value for planted signs, `∏_(e in S) u_e`, and the same held on subgroups, then two copies with common signs would give the open bound `E g² ≤ E N²/E Ẑ²` at once. *It breaks here:* **false** for five parallel bonds, `S` all of them. For small `u` the term of degree 5 in `tanh` gives `16u⁵` in place of `u⁵`; for `u = 1/2` the values are 0.0843 and 0.03125 (exact, `five_bonds.py`). It is true for one or two bonds in `S`. This is also what drives attempt 16.
18. **Interactions of more than two spins.** The convex order can be written for products of any number of spins, all signs fair. *It breaks here:* false for `φ(t) = t`; an exact example with 13 interactions and three independent sign products is in `steps_check.py` (planted/fair = 0.990). For `φ(t) = t²` this example is no counterexample, and 22 million random choices of 4 to 12 interactions with up to five independent sign products gave none (`gridflip.c`, with rounding). The test is not very sharp: with `|g|`, where the statement is false, it finds only 9 violations in as many choices. So the claim may hold for products of any number of spins.
19. **The convex order on every graph.** *It breaks here:* **false** on the wheel with four spokes without a rim bond. Take a triangle `a, b, c` with bonds of strength `u`, and weak bonds of strength `l` from `0` to `a` and `b` and from `x` to `a` and `c`. For `l → 0` the values of `|g|/l²` are `1 + 3m` once and `1 − m` three times if the triangle has no frustration, `m = (u+u²)/(1+u³)`; with frustration they are `1 + n` three times and `|1 − 3n|` once, `n = (u−u²)/(1−u³)`. The planted weight of the first case is `(1+u³)/2`, of the second `(1−u³)/2`. For `m < 1`, `3n < 1` both groups have the sum 4. So for `φ(t) = (t − k)_+` with `k` between `1 − 3n` and `1 − m` planted minus fair is a positive number times `(1 − 3n) − k < 0`. The two single values are the reason: the frustrated case has one very small one, and `φ` does not see how small it is. *Exact example:* `u = 1/2`, `l = 1/100`, all signs fair, planted/fair − 1 = −0.0042; for `t, t², t³, t⁴` it is positive (`wheel_exact.py`).
20. **Two noise steps.** Pei proves his Theorem 1 by writing the noise of the signs as two equal steps and using Jensen's inequality twice. The same argument gives `E g² ≤ E Ẑ g²` if the law `R` with density `(1 + g)/(1 + E_P g)` for `P`, seen on loops only, becomes `P` by one more independent noise `W` whose characters are all `≥ 0`. Then `u_S ≤ E_R y_S` is needed for every set `S` of bonds with even degree at all points (`u_S`, `y_S` the products over `S`), that is `E_P (y_S g) ≥ u_S E_P g`. A constant other than 1 leads to the same condition. *It breaks here:* false for four parallel bonds between `0` and `x`, `S` all four. For strength `1/2` the difference is `−27/820` (exact, `noise_steps.py`), while the claim holds there with 0.439 and 0.605. The reason is that of attempt 17: the term of degree 3 in `tanh`.
