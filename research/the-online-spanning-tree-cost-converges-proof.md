---
rg: 2
id: the-online-spanning-tree-cost-converges-proof
kind: route
title: "Keep only component sizes up to K, let a copy of the buyer refuse dear offers, and finish with a cheap rule: the lower and the upper bound meet"
target: the-online-spanning-tree-cost-converges
requires: []
---

The theorem is due to Zixuan He (doi:10.5281/zenodo.24912202). This is our own write-up of a proof, made from the statements in the abstract. The finite control problem, the choice of its parameters and the use of the completion rule are He's. The coupling in section 5 and the exact count in the repair rule are from Y. Shmalo (doi:10.5281/zenodo.25015683), Lemmas 5.2 and 5.1. The repair rule itself is He's, and the completion rule is Corollary 4 of the 2008 draft of Aldous, Angel and Berestycki.

Constants `C` may depend on `K`, `L`, `A`, but not on `n` or on the buyer. A buyer never needs an edge inside one of their components, so we assume that no such edge is bought. The purchases then form a forest at all times and a spanning tree at the end.

## 1. The control problem

Fix `K ≥ 1` and `L, A > 0`. The state is `x = (x_1, ..., x_K)` with `x_i ≥ 0` and `Σ i x_i ≤ 1`. Put `g = 1 - Σ i x_i` (the pool). The types `τ` of mergers, their rates `r_τ` and their effects `v_τ` are

* `{i,j}` with `i < j ≤ K`: `r = ij x_i x_j`, `v = e_(i+j) - e_i - e_j`;
* `{i,i}` with `i ≤ K`: `r = i^2 x_i^2 / 2`, `v = e_(2i) - 2e_i`;
* `{i,*}` with `i ≤ K`: `r = i x_i g`, `v = -e_i`;

where `e_s = 0` for `s > K`. A control is a measurable `α = (α_τ)` on `[0,1]` with values in `[0,L]`. Let `b(x,α) = Σ v_τ r_τ(x) α_τ` and `f(x,α) = Σ r_τ(x) α_τ^2 / 2`, let `x' = b(x,α)` with `x(0) = e_1`, and

`J(K,L,A) = inf_α { ∫_0^1 f(x,α) dt + A Σ x_i(1) }`.

The set of states is preserved, since the loss of `x_i` is proportional to `x_i` and `g` never decreases. On it `b` and `f` are Lipschitz in `x`, uniformly in `α`. Clearly `J ≤ A`.

## 2. The law of large numbers

For a forest on `n` vertices let `X_i` be the number of components of size `i ≤ K`, divided by `n`. The number of edges between components of type `τ` is `n^2 r_τ(X) + O(n)`; the error comes only from the edges inside components in the case `{i,i}`.

**Lemma 1.** Let a random forest start with `n` single vertices and grow on `[0,T]`, `T ≤ 1`. Suppose that at time `t`, for each type `τ`, there are `N_τ` edges of this type that can be bought, that the edge `e` among them is bought at rate `a_e/(ns)` with `a_e` in `[0,L]`, that the expected price is paid at rate at least `Σ_e a_e^2/(2n^2 s)`, where `s = s(t) > 0` is deterministic, and that `|N_τ/s - n^2 r_τ(X)| ≤ ε n^2`. Then

`E[price paid] + A E Σ X_i(T) ≥ J(K,L,A) - C(ε + n^(-1/2))`.

*Proof.* Let `α_τ(t)` be the mean of `a_e` over the `N_τ` edges, and 0 if there are none. The drift of `X` is `Σ_τ v_τ N_τ α_τ/(n^2 s) = b(X,α) + O(ε)`. (Mergers inside the pool do not change `X`.) By the Cauchy-Schwarz inequality the price is paid at rate at least `Σ_τ N_τ α_τ^2/(2n^2 s) ≥ f(X,α) - Cε`. The martingale part `M` of `X` has fewer than `n` jumps, each at most `2/n` in every coordinate, so `E sup |M| ≤ C n^(-1/2)` by Doob's inequality. Now fix the outcome. The function `α` is then a control on `[0,T]`; continue it by 0 up to time 1, and let `x` be the solution for this control. By Gronwall's inequality `sup_(t ≤ T) |X - x| ≤ C(ε + sup|M|)`. The control costs at least `J`, and `x` is constant after `T`. So `∫_0^T f(X,α) dt + A Σ X_i(T) ≥ J - C(ε + sup|M|)`. Take expectations. QED

**Lemma 2.** Conversely, let `α` be a control, and in the Poisson model buy an edge of type `τ` when its price is at most `α_τ(t)/n`, and nothing inside the pool. Then `E Σ X_i(1) -> Σ x_i(1)`, and the expected price converges to `∫_0^1 f(x,α) dt`.

*Proof.* The same computation, with equality in the price and `ε = O(1/n)`. QED

## 3. Lower bound, Poisson model

**If `L ≥ A`, then `C_n^P ≥ J(K,L,A) - C n^(-1/2)`.**

*Proof.* Take any buyer with finite expected price. A second buyer, the *copy*, buys the same edges except those dearer than `L/n`. If `m` edges are left out, the copy ends with `m+1` components and has saved at least `mL/n`. At time `t` the copy buys the edge `e` at rate `a_e/n = ∫_0^(L/n) p_e(w) dw`, where `p_e(w)` is the probability with which the first buyer accepts the price `w`. So `a_e ≤ L`. Since `0 ≤ p_e ≤ 1`, the price is paid at rate at least `a_e^2/(2n^2)`: the cheapest way to have the integral `a_e/n` is to accept exactly the prices below `a_e/n`. Lemma 1 with `s = 1`, `T = 1`, `ε = O(1/n)` applies to the copy, and `Σ X_i(1) ≤ (m+1)/n`. So

`J - C n^(-1/2) ≤ E[price] - (L/n) E m + (A/n)(E m + 1) ≤ E[price] + A/n`. QED

## 4. Upper bound, Poisson model

**Completion rule.** *Let a forest with `k` components and a remaining time `h` be given. While the remaining time is `u`, buy each edge between two components that is offered at a price of at most `θ = 4/(nu)`. Let `P_u` be the price paid and `k_u` the number of components when the remaining time is `u`. Then `E[P_u + 4(k_u - 1)/(nu)] ≤ 4(k-1)/(nh)`, and almost surely all components are joined before the end.*

*Proof.* With `k` components there are at least `n(k-1)/2` edges between them. Indeed, the sum of the squares of the sizes is largest for `k-1` single vertices and one component of size `n-k+1`, which leaves `(k-1)(2n-k)/2` edges, and `k ≤ n`. As `u` falls, `4(k-1)/(nu)` grows at rate `4(k-1)/(nu^2) = n(k-1)θ^2/4`. Each of the edges between components is bought at rate `θ` and at the mean price `θ/2`, and each purchase lowers the second term by `θ`. So the drift of the sum is at most `θ^2 (n(k-1)/4 - n(k-1)/4) = 0`. While `k ≥ 2`, mergers happen at rate at least `2/u`, which has an infinite integral. QED

**For `0 < h < 1` and `A = 4/h`: `limsup C_n^P ≤ J(K,L,A)/(1-h) + 4/(h(K+1))`.**

*Proof.* The map `(t,w) -> ((1-h)t, w/(1-h))` preserves the Poisson process. So the rule of Lemma 2 can be run in the time `1-h` for `1/(1-h)` times its price. Then use the completion rule. There are at most `n(Σ X_i + 1/(K+1))` components, as at most `n/(K+1)` have more than `K` vertices. In the limit the total is at most `∫ f dt/(1-h) + A Σ x_i(1) + 4/(h(K+1))`. Take the infimum over the controls. QED

**Conclusion.** Let `j ≥ 2` and `J_j = J(j^3, j^3, 4j)`. Here `A = 4j ≤ j^3 = L`, so with `h = 1/j`

`J_j ≤ liminf C_n^P ≤ limsup C_n^P ≤ J_j/(1 - 1/j) + 4j/(j^3+1)`.   (*)

The completion rule with `k = n`, `h = 1` gives `C_n^P ≤ 4`, so `J_j ≤ 4`. The outer terms of (*) differ by at most `4/(j-1) + 4/j^2`, which tends to 0. **So `C_n^P` converges.** The limit `c` is at most 4, and (*) gives `0 ≤ c - J_j ≤ c/j + 4/j^2 ≤ 8/j`.

For fixed parameters `J` can be computed with a known error: `b` is linear and `f` convex in `α`, so one may replace a control by its means over `m` equal time intervals, and then use `m` Euler steps and a grid of mesh `O(1/m)` for the values of the control. The error is `O(1/m)`. He gives an explicit bound, whose constant we did not check.

## 5. Random order, upper bound

Give each edge an independent uniform time in `[0,1]`; this gives the random order. The buyer sees only the order, but can draw such times independently and assign them in this order. Additional randomness does not lower the smallest expected price, so `C_n^R` is the same with and without times.

**Coupling.** *Consider a rule for the Poisson model that buys the edge `e` at time `t` if its price is at most `a_e(t)`, where `a_e(t)` in `[0,1]` depends only on `t` and on the earlier purchases (which edges, and when), and is 0 inside components. In random order, buy `e` if its price is at most `b_e(t) = a_e(t) exp(-∫_0^t a_e)`. Then the purchases (edges and times) have the same distribution, and the expected price is not larger.*

*Proof.* Follow a given history of purchases, which determines all `a_e` and `b_e`. In random order the edge `e` has one uniform point (time, price) in the unit square. The probability that it did not lie below the curve `b_e` before time `t` is `1 - ∫_0^t b_e = exp(-∫_0^t a_e)`. So `e` is bought at the rate `b_e(t)/exp(-∫_0^t a_e) = a_e(t)`, as in the Poisson model, and different edges are independent. The price is uniform on `[0,b_e]` instead of `[0,a_e]`. QED

**Repair.** *A buyer in random order whose purchases form a forest with `k` components at the end can be changed so that they get a spanning tree and pay at most `k-1` more.*

*Proof.* When the old rule refuses `e`, the new one buys it if `e` is a bridge of the graph `Γ` that consists of the purchases so far and of all edges not yet seen, including `e`. Then `Γ` stays connected, so the purchases are connected at the end. Suppose they contain a cycle. It contains an edge `f` that was bought as a bridge, since the old purchases form a forest. When `f` was seen, all other edges of the cycle were in `Γ`, so `f` was not a bridge. Contradiction. So the purchases form a spanning tree, with `k-1` additional edges of price at most 1. QED

**So `limsup C_n^R` is at most the right side of (*).** Use the rule of section 4 with completion only until the remaining time is `u = 4/n`. For large `n` all price limits are at most 1, and they depend only on the time and the current forest. At the end of this rule `E[P_u + (k_u - 1)] ≤ 4(k-1)/(nh)` for the completion phase, by the completion rule with `4/(nu) = 1`. By the coupling and the repair, a buyer in random order gets a tree for at most the bound of section 4.

## 6. Random order, lower bound

**If `L ≥ A`, then `liminf C_n^R ≥ J(K,L,A)`.**

*Proof.* Let `n ≥ L` and `0 < δ < 1`. Take any buyer, and the copy that leaves out all edges dearer than `L/n`. Given the past up to time `t`, each edge not yet seen comes at rate `1/(1-t)` with a uniform price. So the copy buys the unseen edge `e` at rate `a_e/(n(1-t))` with `a_e` in `[0,L]`, and pays at rate at least `a_e^2/(2n^2(1-t))`, as in section 3. We want to use Lemma 1 with `s = 1-t` and `T = 1-δ`. For this we have to count the unseen edges of each type.

*Claim.* With probability tending to 1, for all sets `S, S'` of vertices that are equal or disjoint, and all `t`, the number of unseen edges between `S` and `S'` differs from `1-t` times the number of all edges between them by at most `3n^(3/2)`. For fixed `S`, `S'`, `t` the number is binomial with at most `n^2/2` trials, and by Hoeffding's inequality it is off by more than `2n^(3/2)` with probability at most `2e^(-16n)`. There are at most `2 · 4^n` choices of `S` and `S'`. So the claim holds with `2n^(3/2)` for all `t = i/n`, `i = 0, ..., n`. Between these times the number is monotone in `t`, and its mean changes by at most `n/2`.

The edges are not chosen by the buyer, so the claim is true for the sets that the copy produces: the union of the components of size `i`, for `i ≤ K`, and the pool. Edges inside components are at most `Kn/2`. So for `t ≤ 1-δ` the condition of Lemma 1 holds with `ε = C n^(-1/2)/δ`, outside an event `B` whose probability tends to 0. Let `σ` be the first time at which the condition fails, or `1-δ` if it does not fail before. The proof of Lemma 1 works up to the time `σ`, with the control 0 afterwards. So the expected price paid until `σ` plus `A E Σ X_i(σ)` is at least `J - C(ε + n^(-1/2))`. Since `Σ X_i ≤ 1`, and `σ = 1-δ` outside `B`, the same holds at the time `1-δ` instead of `σ` up to an error of at most `A P(B)`, which tends to 0.

After time `1-δ` the expected number of offers with a price of at most `L/n` is at most `δLn/2`. So if the copy leaves out `m` edges in all, then `E Σ X_i(1-δ) ≤ (E m + 1)/n + δL/2`. Lemma 1 gives

`J - o(1) ≤ E[price] - (L/n) E m + (A/n)(E m + 1) + AδL/2 ≤ E[price] + A/n + AδL/2`.

Let first `n -> ∞` and then `δ -> 0`. QED

With `K = L = j^3` and `A = 4j`, sections 5 and 6 give (*) for `C_n^R`. **So `C_n^R` converges to the same `c`.**
