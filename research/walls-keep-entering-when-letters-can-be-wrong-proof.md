---
rg: 2
id: walls-keep-entering-when-letters-can-be-wrong-proof
kind: route
title: "Few walls enter, so the state is cheap, so most ways to the root are free of holes, so walls enter"
target: walls-keep-entering-when-letters-can-be-wrong
requires: [finitely-many-rules-allow-stationary-without-gibbs, thick-wires-nine-facts]
---

*17 December 2026. Written by one AI agent. A second one, who had read earlier versions of the proof for right letters and so didn't come to it fresh, read this line by line and found it correct, given the two assumptions. No human expert has read it, nothing was formalized, and the literature was not searched. It is not called new.*

**Least sure of:** (10) and (11), which are assumed.

"Step 1", "Step 3 (i)" and "Step 3 (ii)", formula (6), Lemmas 1, 2, 3, 5 and the signs `P̃`, `w(e)`, `v_*`, `t_e`, `A_∅`, `A_e`, `p(v)`, `p_e`, `ϱ`, `𝓔_e` are those of Section 4 of `finitely-many-rules-allow-stationary-without-gibbs-proof`. `J_in` = the current that enters, `δ = log(1+θ)`.

**0. The budget.** Formula (6) uses only that `μ` is stationary and that all moves but those at the outer ends are reversible. The flips of the letters are. So `4𝓔⁺ <= θJ_in`, where `𝓔⁺ = 𝓔 + Σ_e 𝓔_e`. If `𝐑𝓔⁺ > 1`, then `J_in >= 4/(θ𝐑)`, and we are done. From now on `𝓔⁺ <= 1/𝐑`.

**1. Most ways are free of bad places.** A place `x` lies on the way `w(e)` for a share `(r_0/r_x)^b` of all ends `e`. So the mean over `e` of `∫ f² 1(some bad place on w(e))` is at most

    Σ_x (r_0/r_x)^b ∫ f² 1(bad at x)  <=  max_x [ (r_0/r_x)^b / d_x ] · Σ_x d_x ∫ f² 1(bad at x)
                                      <=  C r_0^(1+α+Cε) ( r_0^(-2-α) + 𝓔⁺ ).

The maximum is at `r_0`, because `1+α+Cε < b`. As `𝓔⁺ <= 1/𝐑`, the right side is at most `C r_0^(-8Nε)` for small `ε`. *This is where the tree has to be wide.*

**2. Good letters.** Fix the letters, with no bad place on `w(e)`, and let `G` be the indicator of such letters. Steps 3 (i) and (ii) move only wires in the slice `y = 0` along `w(e)`, and this changes no letter. So their inequalities hold for each good pattern of letters, with the weights `p(v)` that belong to it, and can be added up with the law of the letters. They use: `P̃(s^(v)) = p(v)P̃(s)`; `p(v) >= r^(-α-Cε)`; `Σ_v p(v) <= κ_0 := r_0^(1-α+Cε)`; and Lemmas 1 and 2, which need W1 to W3 only. Lemma 3, where it matters that all places are alike, is not used. The ghost cells behind the root have right letters.

**3. The one place where symmetry was used.** In Step 3 (ii) all labels on `w(e)` are changed, and this keeps the weights of the patterns without a wall on `w(e)`. With wrong letters it doesn't. **But nearly.** `t_e` has each sign with probability 1/2. Given `t_e`, the rest of `w(e)` follows it without a wall, except with probability at most `κ_0`, whatever the labels of the side arms are. (By W6 they are drawn without looking at `w(e)`. The weight `p(v)` may depend on the sign before `v`; the bounds hold for both signs.) So the two weights differ by a factor `1 ± Cκ_0`, and the norm in question differs from `A_e` by at most `Cκ_0 A_e`. This is small against `δ`, because `α > 1` and `Nε` is small. `A_∅` isn't touched. The move at the end `e` uses the symmetry too, in Lemma 5 and in `P̃(z_1|-t)/P̃(z_1|t) >= p_e`; there the letters are right.

**4. End.** By 1. and Step 3 (i), `f²` has at most a small part of its mass where a wall or a bad place is on `w(e)`, in the mean over `e`. Call it `κ_1`. So the mean over `e` of `A_∅²` is at least 1/2, and as in Step 3 (ii)

    δ²/8  <=  C(s) 𝐑 (𝓔 + Σ_e 𝓔_e) + C(κ_0² + δ²κ_1).

The last term is small against the left side. With 0.: `J_in >= θ/(C(s)𝐑)`. ∎
