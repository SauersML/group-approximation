---
rg: 2
id: an-automaton-that-forgets-every-start-is-decoupled-proof
kind: route
title: "Before a rare word there is always a period in which almost nothing is spent; couple the state with mu there, and splice"
target: an-automaton-that-forgets-every-start-is-decoupled
requires: []
---

Notation as in `an-automaton-that-forgets-every-start-is-decoupled`. `D( . | . )` is relative entropy. "Free motion" is the automaton without any conditioning.

**Step 0: one time slice is enough.** Let `S = floor(delta n/(2r))` and let `eta` be the state at time `-S`. Given `eta`, the events `A` and `B` at time 0 are independent, since the sets of places at time `-S` on which they depend, at distance at most `rS` from the places of `A` and of `B`, are disjoint. So it is enough to show

(1) `|log P_S(eta,A) - log mu(A)| <= e_n n` for all states `eta` and all words `A` of length `n`.

The mean over `eta` gives the theorem for words, and adding up over the words of an event gives it for events. We first show

(2) `log(1/mu(A)) <= log(1/P_S(eta,A)) + e_n n`.

**Step 1: a cheap period.** Let `I` be the interval of `A`, `N_t` the set of places at distance at most `r(S-t)` from `I`, and `X_t` the letters on `N_t` at time `t`, `0 <= t <= S`, for the start `eta`. The law of `X_{t+1}` in free motion depends on `X_t` only. Let `Q` be the law of `(X_0, ..., X_S)` given `A` at time `S`. Then `D(Q | free) = log(1/P_S(eta,A)) <= nq`. By the chain rule this is the sum of the costs

`R_t` = mean under `Q` of `D( Q(X_{t+1} | X_0, ..., X_t) | free law of X_{t+1} given X_t )`.

Fix `T`. If `n` is large compared with `T`, there are at least `delta n/(4r(T+1))` disjoint periods of `T+1` steps in `[0,S]`. So one of them has total cost at most `c_T = 4rq(T+1)/delta`. This does not depend on `n`. Let it run from `t_0` to `t_1 = t_0+T+1`, and let `t' = t_0+T`. The case `t_0 = 0` is allowed.

**Step 2: a coupling with the stationary process.** Fix `M` as well. Let `zeta` be a state on `N_{t_0}` with the law `mu`, independent of the process under `Q`. Cut `N_{t'}` into blocks of `H = MT` letters with corridors of `2rT` letters between them; at the ends fewer than `H + 2rT` letters are left over. Let `m` be the number of blocks. In free motion from a given state at time `t_0` the blocks at time `t'` are independent, since they depend on disjoint sets of places at time `t_0`, and these lie in `N_{t_0}`. Let `pi_k(x)` be the law of block `k` after `T` free steps from `x`; states on `N_{t_0}` may be continued to `Z` in any way. By (E0), `pi_k(X_{t_0})` and `pi_k(zeta)` have distance at most `2A_M(T)`.

Let `V_k` be block `k` of `X_{t'}`. By data processing and the chain rule, the means `d_k` of the relative entropies of `Q(V_k | X_0, ..., X_{t_0}, V_1, ..., V_{k-1})` with respect to `pi_k(X_{t_0})` add up to at most `c_T`. Now choose one block after another: given everything before, take the best coupling of `V_k` with a block `U_k` of law `pi_k(zeta)`. By the inequalities of Pinsker, Jensen and Cauchy-Schwarz

`sum_k Prob(U_k ≠ V_k) <= 2m A_M(T) + sum_k (d_k/2)^{1/2} <= 2m A_M(T) + (m c_T/2)^{1/2}`.

Fill in the other letters of `U` on `N_{t'}` with the law of the free motion from `zeta`, given the blocks `U_k`. Fill in the rest of the process with `Q`, given `X_0, ..., X_{t_0}` and the blocks `V_k`, independently of `zeta` and `U`. Then the process has the law `Q`, and `U` has the law of `mu` after `T` free steps, that is, the law `mu` on `N_{t'}`. Let `Delta` be the set of places of `N_{t'}` at which `U` and `X_{t'}` differ. Counting corridors and leftovers as different,

(3) `mean of |Delta| <= |N_{t'}| (2A_M(T) + 2r/M) + O(|N_{t'}|^{1/2})`,

where the constant in the last term depends on `T`, `M` and `delta`, but not on `n`, `eta` and `A`.

**Step 3: the state at time t_1 is cheap to reach from mu.** Take one free step from `U`. The result has the law `mu` on `N_{t_1}`. The rest of the process was filled in without looking at `U`; so given `X_0, ..., X_{t'}` the state `X_{t_1}` is independent of `U`. By data processing and convexity,

`D( Q(X_{t_1}) | mu on N_{t_1} ) <= R_{t'} + mean of log( Pfree(X_{t_1} | X_{t'}) / Pfree(X_{t_1} | U) ) <= c_T + (2r+1) q · mean of |Delta|`.

Here `Pfree(y | x)` is the probability of `y` after one free step from `x`. In the last inequality, a letter whose parents agree contributes the quotient 1. Every other letter contributes at most `1/p`, and there are at most `(2r+1)|Delta|` of them.

**Step 4: splice.** Compare `(X_{t_1}, ..., X_S)` under `Q` with the stationary process that starts at time `t_1` with `mu`. The relative entropy is at most the bound of Step 3 plus the sum of the costs `R_t` over `t >= t_1`, since forgetting the history before `t_1` only lowers these costs. This sum is at most `log(1/P_S(eta,A))`. Under `Q` the event `A` is certain, so the relative entropy is at least `log(1/mu(A))`. With `|N_t| <= (1+delta)n`:

`log(1/mu(A)) <= log(1/P_S(eta,A)) + c_T + (2r+1) q (1+delta) n (2A_M(T) + 2r/M) + O(n^{1/2})`.

Divide by `n`, and let first `n`, then `T`, then `M` go to infinity. This gives (2), uniformly in `eta` and `A`.

**The other direction.** Let `Q` be the law of the stationary process on `0, ..., S`, given `A` at time `S`. Its relative entropy with respect to the stationary process is `log(1/mu(A)) <= nq`. It is the cost of the first state plus the sum of the `R_t`, so Step 1 holds as before. In Step 2 let `zeta` have the law `P_{t_0}(eta, .)`; for `t_0 = 0` this is the state `eta` itself. The distance of `pi_k(X_{t_0})` and `pi_k(zeta)` is again at most `2A_M(T)`, and `U` has the law `P_{t'}(eta, .)`. Steps 3 and 4 then compare with the process from `eta` in place of the stationary one, and give `log(1/P_S(eta,A)) <= log(1/mu(A)) + e_n n`. With (2) this is (1). ∎
