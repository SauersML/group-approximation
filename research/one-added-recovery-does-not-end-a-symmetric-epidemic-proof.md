---
rg: 2
id: one-added-recovery-does-not-end-a-symmetric-epidemic-proof
kind: route
title: "A recovery at a typical moment shortly after the given one does no harm, so the short time in between lights the network; cut it into two windows: the person is infected again in the first and lights the network in the second"
target: one-added-recovery-does-not-end-a-symmetric-epidemic
requires: [large-outbreaks-of-symmetric-epidemics-meet]
---

Setting and notation are those of the claim page. An *infection path* follows infected vertices and transmissions forward in time; it may stay at a vertex as long as this vertex has no recovery. The noise (arrows and recoveries) is defined for all times, also negative ones. `ψ_δ` is the function of `large-outbreaks-of-symmetric-epidemics-meet`: if `S, S'` are independent, positively associated, with the same law, and `P(|S| ≤ δn) ≤ q`, then `P(S ∩ S' = ∅) ≤ ψ_δ(q)`, and `ψ_δ(q) -> 0` as `q -> 0`. We take it nondecreasing in `q`.

## 1. One added recovery

There is no outside infection at first. Let `I^z_t` be the infected set if a recovery is added at the point `z = (x,s)`. Put

`ε = P( |I_u \ {x}| ≤ δn )` and `b = P( |I^z_u \ {x}| ≤ δn/4 )`.

**Theorem 1, exact form.** For every `0 < κ ≤ 1`, with `q = sqrt(2ε/κ)/b`,

`b ≤ ε/b + 2κ + 2 sqrt(q) + ψ_(δ/4)(sqrt(q))`, or `q ≥ 1`.

Take `κ = sqrt(ε)`. If `b` stays above a fixed number while `ε -> 0`, the right side tends to 0. So `b ≤ β_δ(ε)` with a function `β_δ` that depends on `δ` only and tends to 0.

*Proof.* Let `q < 1`. All events "at most … vertices are reached" are decreasing in the infection, so by Harris' inequality they are never negatively correlated.

**Step 1 (`x` is infected at time `s`).** If `x` is not in `I_s`, then `I_u = I^z_u`. So `P(x not in I_s) · b ≤ ε`. From a full start `P(x not in I_t)` does not decrease with `t`. Hence `P(x not in I_t) ≤ ε/b` for all `t ≤ s`.

**Step 2 (a recovery shortly after `s` is harmless).** We find a fixed time `s'` in `(s,u]` with `μ_x (s'-s) ≤ κ` such that, with a recovery added at `z' = (x,s')` instead of `z`, at most `δn` vertices other than `x` are infected at time `u` only with probability `≤ sqrt(2ε/κ)`. If `μ_x (u-s) ≤ κ`, take `s' = u`: this recovery changes nothing outside `x`, and `ε ≤ sqrt(2ε/κ)`. Otherwise let `W = (s, s+κ/μ_x)`, let `N` be the number of recoveries of `x` in `W`, and let `A` be the event of probability `ε`. For a Poisson process

`E[N; A] = ∫_W μ_x P( A holds after adding a recovery at (x,r) ) dr`,

and `E[N; A] ≤ sqrt( ε E N² ) ≤ sqrt(2κε)`. So the mean over `r` in `W` of the probability in the integral is at most `sqrt(2ε/κ)`, and some `r = s'` is as wanted.

**Step 3 (the time right after `s` lights the network).** For an interval `J` in `[s,s')` let `A(J)` be the set of all vertices `v ≠ x` that are reached at time `u` by a path which leaves `x` at a time `e` in `J` and is not at `x` during `(e, sup J]`. Later it may visit `x`. A path that ends at time `u` in a vertex `v ≠ x` and avoids `z'` either avoids `z`, or it is at `x` at time `s` and not at `x` at time `s'`. In the second case its last time at `x` before `s'` lies in `[s,s')`, and `v` is in `A([s,s'))`. So, if `|I^z_u \ {x}| ≤ δn/2` and `|A([s,s'))| ≤ δn/2`, then the event of step 2 holds for `z'`. By Harris

`P( |A([s,s'))| ≤ δn/2 ) ≤ sqrt(2ε/κ)/b = q`.

**Step 4 (two windows).** Let `f(w) = P( |A([s,w))| ≤ δn/4 )`. This is continuous in `w`, tends to 1 as `w` decreases to `s`, and `f(s') ≤ q`. Choose `w` in `(s,s')` with `f(w) = sqrt(q)`. Since `A([s,s'))` is contained in the union of `A([s,w))` and `A([w,s'))`, Harris gives `sqrt(q) · P( |A([w,s'))| ≤ δn/4 ) ≤ q`. So **both windows are reliable**: each of the two sets has at most `δn/4` elements only with probability `≤ sqrt(q)`.

**Step 5 (`x` is infected again during the first window).** Reflect time by `t -> s+w-t`. The window `[s,w)` becomes `(s,w]`, and `u` becomes `m = s-(u-w) ≤ s`. Let `S'` be the set of all `v ≠ x` from which, starting at time `m`, a path arrives at `x` at a time `e'` in `(s,w]` and is not at `x` during `[s,e')`. Since the weights are symmetric, `S'` has the law of `A([s,w))`.

If `m ≤ 0` and `S'` is not empty, then such a path is somewhere at time 0, where everybody is infected. So `x` is infected at a time in `(s,w]` by a path that is not at `x` at time `s`. This fails with probability at most `sqrt(q)`.

Let `m > 0`. Let `S` be the set `A([s,w))` shifted in time by `m-u`. So `S` consists of the vertices reached at time `m` from exits of `x` in the window `J' = [s,w) + (m-u)`, which ends at `m-(u-w) ≤ m`. The sets `S` and `S'` have the same law, are positively associated, and depend on the noise before and after `m`, so they are independent. They meet with probability at least `1 - ψ_(δ/4)(sqrt(q))`. By step 1, `x` is infected at the first positive time of `J'` with probability at least `1 - ε/b`, and it has no recovery during `J'` with probability at least `1-κ`, since `J'` has length `w-s ≤ κ/μ_x`. If all this happens, take `v` in `S ∩ S'`. A path leaves `x` during `J'` (if this is before time 0, it is at an infected vertex at time 0), reaches `v` at time `m`, and arrives at `x` at a time in `(s,w]`, and it is not at `x` at time `s`. The added recovery does not cut it.

So in both cases, with an added recovery at `z`, `x` is infected again at a time in `(s,w]` with probability at least `1 - ε/b - κ - sqrt(q) - ψ_(δ/4)(sqrt(q))`.

**Step 6 (and then it lights the network).** With probability at least `1-κ` the vertex `x` has no other recovery in `(s,s')`. Then it stays infected during the second window `[w,s')`, and `A([w,s'))` is contained in `I^z_u`. By step 4 this set has more than `δn/4` elements with probability at least `1 - sqrt(q)`. Adding up the exceptional probabilities gives the theorem. ∎

**With outside infection** (remark of the reader). The same proof works if paths may also begin with an infection from outside. Step 1 needs only the full start, and in steps 5 and 6 the sets `S`, `S'` and `A(J)` are made of paths from `x` and to `x`, as before.

Symmetry is used in step 5 only.

## 2. Any bounded number of recoveries of steady hubs

The setting is that of Theorem 2 on the claim page. A hub, that is, a vertex of `H`, is infected before its first given recovery. After a recovery it can be infected again, and then it stays infected until its next given recovery. Let `m ≥ 1`.

Let `N_1 = 1`, `N_r = r N_(r-1) + 2r - 1` for `r ≥ 2`, and `N = (m+1)(N_m + 1) + m`. Let `δ' = δ/(kN)`.

**Theorem 2, exact form.** If `ε < η^(kN)`, then at every fixed time `u` at most `δ'n` vertices outside `H` are infected with probability at most `η + m ψ_(δ')(η)`.

*Proof.* For a hub `x`, a time `t` and `0 ≤ a < b ≤ ∞` let `A_x[a,b)` be the set of vertices outside `H` that are reached at time `t` by a path which leaves `x` at a time in `(t-b, t-a]` and is never at a hub after that. Its law does not depend on `t`. *Small* means: at most `δ'n` elements.

**Step 1 (some hub has many reliable windows).** For every hub `x` let `t_0 = 0` and let `t_j` be the infimum of all `t > t_(j-1)` for which `A_x[t_(j-1),t)` is small with probability `≤ η`. Stop after `N` steps, or as soon as there is no such `t` (then put `t_j = ∞`). Up to its last point every window `[t_(j-1),t_j)` gives a small set with probability `≥ η`, by continuity. If every hub stopped with `t_j = ∞` for some `j ≤ N`, then the infected set of the reference process outside `H` would be the union of at most `kN` such sets. By Harris all of them would be small with probability `≥ η^(kN) > ε`, and then at most `kNδ'n = δn` vertices would be infected. This is a contradiction. So there is a hub `x` with `0 = t_0 < t_1 < … < t_N < ∞` such that `A_x[t_(j-1),t_j)` is small with probability `≤ η` for all `j`. Fix it. Let `ℓ_j = t_j - t_(j-1)`, and let `s_1 < … < s_r` be its recovery times before `u`, `r ≤ m`.

**Step 2 (return).** For a recovery time `s = s_l` let `E_j^l = (s - t_(j-1) - t_j, s - 2t_(j-1)]`. *If `x` is infected during all of `E_j^l` (for `j = 1`: up to `s_l`), then `x` is infected again at a time in `[s, s+ℓ_j)`, except on an event of probability at most `ψ_(δ')(η)`, which does not depend on the recoveries.* Indeed, form `S = A_x[t_(j-1),t_j)` at time `s - t_(j-1)`; its exits from `x` are in `E_j^l`. Let `S'` be the set of vertices outside `H` from which, starting at that time, a path without hubs arrives at `x` at a time in `[s, s+ℓ_j)`. By reflection `S'` has the law of `S`, and both are independent. If they meet, there is a path from `x` during `E_j^l` to `x` during `[s,s+ℓ_j)` that visits no hub in between. So no given recovery cuts it.

The windows `E_j^l`, `j = 1, 2, …`, are disjoint. They lie before `s_l`, one before the other: `E_(j+1)^l` ends before `E_j^l` starts.

**Step 3 (claim).** *Among any `N_l` consecutive indices there is an index `j` such that `x` is infected during all of `E_j^l` (up to `s_l`) with probability at least `1-(l-1)ψ`, where `ψ = ψ_(δ')(η)`.* For `l = 1` this is clear, since `x` is infected before `s_1`. Let `l ≥ 2`. At most `l-1` of the windows contain one of the times `s_1, …, s_(l-1)`. The other windows, at least `l(N_(l-1)+1)` of them, lie in the `l` gaps before `s_1`, between `s_1` and `s_2`, …, between `s_(l-1)` and `s_l`. So one gap contains at least `N_(l-1)+1` of them, with consecutive indices. If it is the first gap, we are done. Let it be the gap from `s_i` to `s_(i+1)` with `1 ≤ i ≤ l-1`, and let `j_0` be the smallest of these indices. Apply the claim for `i` to the next `N_i` indices. It gives an index `j > j_0` in this list such that `x` is infected during `E_j^i` with probability at least `1-(i-1)ψ`. By step 2, `x` is infected again before `s_i + ℓ_j`, with probability at least `1-iψ`. Now `E_j^l` has length `ℓ_j` and lies in this gap, so `s_i+ℓ_j` is not later than the end of `E_j^l`, and this is before the start of `E_(j-1)^l`. This last window lies in the same gap. So `x` is infected during all of `E_(j-1)^l`, with probability at least `1-(l-1)ψ`.

**Step 4 (time `u`).** The windows `F_j = (u-t_j, u-t_(j-1)]`, `j = 1, …, N`, are disjoint. At most `m` of them contain a recovery time of `x`. So one of the at most `m+1` gaps, now including the one after the last recovery, contains at least `N_m+1` of them, with consecutive indices. As in step 3 there is an index `j'` such that `x` is infected during all of `F_(j')` with probability at least `1-mψ`. Then `A_x[t_(j'-1),t_(j'))`, formed at time `u`, is infected at time `u`, and it is small with probability at most `η`. ∎

For the claim page take `η = (2ε)^(1/(kN))`. The numbers `N` and `δ'` do not depend on `ε`.
