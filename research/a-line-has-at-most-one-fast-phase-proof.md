---
rg: 2
id: a-line-has-at-most-one-fast-phase-proof
kind: route
title: "Put a fast phase on a Cantor set, wait until the holes close, and count the letters changed by hand"
target: a-line-has-at-most-one-fast-phase
requires: []
---

Setting and notation as in `a-line-has-at-most-one-fast-phase`. `nu` is stationary with (Fb), `mu` is any stationary measure. "Distance" of two laws is total variation distance. For a finite set `W` of places, `nu(x_W)` is the probability of the letters `x_W`. "Free" means: by the rule of the automaton.

**(N)** By stationarity `nu(x_W)` is a mean, over states at the time before, of products of `|W|` factors in `[p,1]`. So if `S` is a set of `u` places in `W`, then `nu(x_W) >= p^u nu(x_(W without S))`.

**Plan.** Run the automaton in the state `mu`. By hand, put `nu` on a Cantor set in an interval of length `n`. Wait until the smallest holes are closed, correct the few places that are still wrong, wait until the next larger holes are closed, and so on. In the end the whole interval carries exactly the law `nu`, and only `o(n)` letters were changed by hand. Each change costs a bounded factor in probability.

## 1. Changes by hand have a price

**Lemma 1.** Let `X` be the free process with the start `mu`, except that at finitely many times some letters of the state are changed by hand. Which ones, and into what, may depend on the past and on extra randomness, which is independent of the start and of the noise of the automaton. Let `F` be the total number of changed letters. Let `E` be an event about the state at a time later than the last change. Then for every `F_0 >= 0`

`Prob(E and F <= F_0) <= p^(-(2r+1)F_0) mu(E)`.

*Proof.* Fix the extra randomness. Look at the path of the states just before the changes; the changed states are functions of it. A change of `u` letters concerns at most `(2r+1)u` letters of the next state, and the probability of each of these changes by a factor of at most `1/p`. So where `F <= F_0`, the law of this path has a density of at most `p^(-(2r+1)F_0)` with respect to the free process with the start `mu`. At the time of `E` nothing is changed. In the free process `E` has probability `mu(E)`. Now average over the extra randomness. []

## 2. Holes close

Let `H >= 1` be an integer with `H >= 6rq/g`. It is fixed from now on. Let `w` (length of a hole) and `M` be positive integers.

**The pattern.** `V` is a union of `N` disjoint intervals of length `(M(H+1) + H)w` each, no two of them adjacent. Cut each of them into `M+1` *islands* of length `Hw` with `M` *holes* of length `w` between them, beginning and ending with an island. `V^-` is the union of all islands. Put `s = ceil(3qw/g)`.

**Lemma 2.** Let `T*` and `l` be given. There is a function `d(w) -> 0` for `w -> infinity`, depending only on `T*, l` and the constants of `nu` and the rule, with the following property. Start the free process with a law `λ` whose restriction to `V^-` is `nu`; elsewhere anything is allowed. Let `s <= t <= s + T*`, let `J` be an interval of length at most `l`, and suppose that all places within distance `rt` of `J` lie in ONE of the `N` intervals of `V`. Then the distance between the law at time `t` and `nu` on `J` is at most `d(w)`.

*Proof.* Let `I'` be the interval of all places within distance `rt` of `J`, and `L <= l + 2rt` its length. Let `z` be the number of places of `I'` in holes. If `I'` meets `i >= 2` holes, it contains the `i-1` islands between them, so `L >= (i-1)Hw`. Hence `z <= iw <= w + L/H`, and this is also true for `i = 0, 1`. Since `L <= 6rqw/g + c_1` with `c_1 = l + 2r(1+T*)`, we get `z <= 2w + c_1`.

The density of `λ` with respect to `nu` on `I'` is at most `p^(-z)`: on the one hand `λ(x_(I')) <= λ(x on I' ∩ V^-) = nu(x on I' ∩ V^-)`, whatever stands in the holes; on the other hand `nu(x_(I')) >= p^z nu(x on I' ∩ V^-)` by (N).

Let `A` be an event on `J`. The function `f(x) = P_t(x,A)` depends on `x` on `I'` only. Its `nu`-mean is `nu(A)`, and the `nu`-mean of `|f - nu(A)|` is `2( nu(B and A_t) - nu(B)nu(A_t) )` with `B = {f > nu(A)}`, an event on `I'`. So by (Fb) the probability of `A` at time `t` differs from `nu(A)` by at most

`p^(-z) · 2C L^C exp(bl) exp(-gt) <= 2C L^C exp(bl + qc_1) exp(-qw)`,

since `qz - gt <= 2qw + qc_1 - 3qw`. And `L` is at most linear in `w`. []

## 3. Coupling

**Lemma 3.** For every `e > 0` there are numbers `T*, l, C*` and `delta > 0`, depending only on `e` and the constants of `nu` and the rule, such that the following holds. Let `K` be a union of `N` disjoint intervals. Let `X_0, X_1, ...` be the free process with some start, such that for all `0 <= t <= T*` and all intervals `J` of length at most `l` that lie in one of the `N` intervals of `K` the distance between the law of `X_t` and `nu` on `J` is at most `delta`. Then, using the path `X_0, ..., X_(T*)` and extra randomness, one can choose a state `U` with the law `nu` such that on average at most `e|K| + C* N` places of `K` have different letters in `U` and `X_(T*)`.

*Proof.* **Typical states forget on blocks.** Let `kappa = g/(2(log|𝒜| + b))` (there are at least two letters), `h_T = floor(kappa T)` and `l_T = h_T + 2rT`. Let `phi_(T,y)(x)` be the distance between `P_T(x, .)` and `nu` on the block `[y, y+h_T)`. It depends on `x` on an interval of length `l_T` only. For each word `v` on the block, the `nu`-mean of `|P_T(x,v) - nu(v)|` is at most `2C l_T^C exp(b h_T) exp(-gT)`, as in Section 2. There are `|𝒜|^(h_T)` words. So the `nu`-mean of `phi_(T,y)` is at most

`tau_T = C l_T^C exp( (log|𝒜| + b) kappa T - gT ) = C l_T^C exp(-gT/2) -> 0`.

Put `kappa' = kappa/(2(kappa+2r))`. We only use `T` so large that `h_T >= max(1, kappa T/2)`; then `h_T/l_T >= kappa'`.

**Stages.** Take `m` and integers `T_1 > T_2 > ... > T_m` with `T_(j+1) <= a T_j`; `m`, `a` and the `T_j` are chosen below. Let `s_j = T_1 + ... + T_j`, `T* = s_m`, `l = l_(T_1)`. Let `U_0` have the law `nu`, independent of `X`. We construct `X` and `U` at the times `s_1, ..., s_m` such that each of the two, given the past of both, moves freely. So `X` keeps its law, and `U_(s_j)` always has the law `nu`. Given the past of both, `U_(s_j)` can be drawn after `X_(s_j)`, with extra randomness, and the later steps of `X` do not depend on it given the path of `X`. This is what is meant in the lemma. We also construct sets `G_j` in `K`, each a union of disjoint *good intervals*, on which `X` and `U` agree at time `s_j`. `G_0` is empty.

Stage `j`. Write `T = T_j`. The *pieces* are

- each good interval of `G_(j-1)`, shortened by `rT` places at both ends (if something is left);
- in each gap, all blocks `[y, y+h_T)` with `y` in `l_T Z` for which `[y - rT, y + h_T + rT)` lies in the gap. A *gap* is a maximal interval without places of `G_(j-1)` in one of the `N` intervals of `K`.

Given the states at time `s_(j-1)`, the letters at time `s_j` on different pieces are independent, for `X` as well as for `U`, since they depend on disjoint sets of places. On a shortened good interval the two laws are equal; we let `X` and `U` agree there. On a block the two laws have distance at most `phi_(T,y)(X) + phi_(T,y)(U)`, states at time `s_(j-1)`; we use the best coupling. The letters outside the pieces are filled in with the right conditional laws, for `X` and `U` independently. `G_j` consists of the shortened good intervals and of the blocks on which `X` and `U` agree.

**Counting.** Let `beta_j` be the mean number of places of `K` outside `G_j`. So `beta_0 = |K|`.

- *Not covered by blocks.* In a gap of length `u` there are at least `(u - 2l_T)/l_T` blocks. So they leave at most `(1-kappa')u + 2l_T` places uncovered.
- *Blocks that fail.* The intervals `[y - rT, y + h_T + rT)` with `y` in `l_T Z` are disjoint and have length `l_T`. So at most `|K|/l_T` of them lie in one of the intervals of `K`, whatever happened before. For each of these `y` the probability that it belongs to a block of stage `j` and that this block fails is at most the mean of `phi_(T,y)(X) + phi_(T,y)(U)`. Since `phi` has values in `[0,1]` and depends on an interval of length `l_T <= l`, this is at most `2 tau_T + delta`. A failed block costs `h_T` places. Together this is at most `|K|(2 tau_T + delta)`.
- *Number of gaps.* A good interval in `G_(j-1)` was a block at some stage `i <= j-1`, of length at least `kappa T_i/2`, and has since lost at most `2r(T_(i+1) + T_(i+2) + ...) <= 4raT_i` places, for `a <= 1/2`. Let `a <= kappa/(16r)`. Then its length is at least `kappa T_i/4 >= kappa T_(j-1)/4`. So for `j >= 2` there are at most `4|K|/(kappa T_(j-1))` good intervals, and at most `N` more gaps than good intervals. Each good interval loses at most `2rT_j` places by the shortening. So the terms `2l_T` for the gaps and the shortening cost together at most `2 l_(T_j) N + (4/kappa)(2(kappa+2r) + 2r) a |K|` places. For `j = 1` there are no good intervals, and there are at most `N` gaps.

With `c_2 = (4/kappa)(2kappa + 6r)` this gives

`beta_j <= (1-kappa') beta_(j-1) + |K|( c_2 a + 2 tau_(T_j) + delta ) + 2 l N`,

and so

`beta_m <= (1-kappa')^m |K| + (1/kappa')( |K|( c_2 a + 2 max_j tau_(T_j) + delta ) + 2 l N )`.

Choose `m` with `(1-kappa')^m <= e/4`, then `a <= min(1/2, kappa/(16r))` with `c_2 a/kappa' <= e/4`, then `T_m` so large that `h_T >= max(1, kappa T/2)` and `2 tau_T/kappa' <= e/4` for all `T >= T_m`, then `T_(m-1), ..., T_1`, and `delta = kappa' e/4`. Then `beta_m <= e|K| + C*N` with `C* = 2l/kappa'`. []

## 4. One round

**Lemma 4.** For every `e > 0` there are `w_0` and `M_0`, depending only on `e` and the constants of `nu` and the rule, such that for all `w >= w_0`, `M >= M_0`, every `N` and every pattern `V` as in Section 2 the following holds. Start the free process with a law whose restriction to `V^-` is `nu`. Then there is a time `t` such that, using the path up to time `t` and extra randomness, one can choose a state `U` with the law `nu` which on average differs from the state at time `t` in at most `e|V|` places of `V`.

*Proof.* Take `T*, l, C*, delta` from Lemma 3 for `e/2` in place of `e`. Take `w_0 >= C* + T* + 1` so large that `d(w) <= delta` for `w >= w_0` in Lemma 2. Let `t = s + T*`, and let `K` be `V` without `rt` places at both ends of each of its `N` intervals. (If nothing is left of an interval, what follows is still true.) By Lemma 2 the process from time `s` on satisfies the assumption of Lemma 3. So `U` can be chosen such that on average at most `(e/2)|K| + C*N` places of `K` differ. Count all places of `V` outside `K` as different, too. There are at most `2rtN` of them. Together these are at most

`(e/2)|V| + N(C* + 2r(s+T*)) <= (e/2)|V| + c_3 w N` with `c_3 = 1 + 2r(3q/g + 2)`.

And `N <= |V|/(Mw)`. So `M_0 = 2c_3/e` is enough. []

## 5. Many scales: proof of part 1

Let `0 < eps < 1`. Put `eta = eps^2/(8(2r+1)q)` and `gamma = (1 + 1/(2H))^(-1) < 1`. Choose `k` with `gamma^k <= eta/2`, then `e = eta/(2k)`, and `w_0, M_0` from Lemma 4 for this `e`.

**The Cantor set.** Let `R` be an integer with `M := RH >= M_0`, and `rho = R(H+1) + 1`. Then `(M(H+1) + H)w = H rho w`: an interval of length `H rho w` can be cut into islands of length `Hw` and holes of length `w` as in Section 2. Let `w >= w_0`, and let `V_0` be an interval of length `H rho^k w`. For `j = 1, ..., k` let `V_j = (V_(j-1))^-`, with holes of length `rho^(k-j) w`. So `V_j` is a union of disjoint intervals of length `H rho^(k-j) w`. The share that is left in one round is

`|V_j|/|V_(j-1)| = (M+1)H/((M+1)H + M) <= gamma`, so `|V_k| <= gamma^k |V_0|`.

**The construction.** Start the automaton with the law `mu`. At time 0 change the letters on `V_k` by hand into a sample of `nu`, independent of everything. This changes at most `|V_k|` letters. Then do `k` rounds, for `j = k, k-1, ..., 1`, each with fresh extra randomness. Every round starts afresh with the exact law `nu` on the islands, so errors do not pass from one round to the next. At the beginning of the round the state has the law `nu` on `V_j = (V_(j-1))^-`. Let the automaton run freely for the time in Lemma 4, for `V = V_(j-1)`, and change the state on `V_(j-1)` by hand into the state `U` of the lemma. On average this changes at most `e|V_(j-1)| <= e|V_0|` letters. Now the state has the law `nu` on `V_(j-1)`, and the next round can begin.

After the last round the state has the law `nu` on the whole interval `V_0`. The number `F` of letters changed by hand has a mean of at most `(gamma^k + ke)|V_0| <= eta|V_0|`.

**The price.** Let `I` be an interval of length `n`, and let `E` be an event on `I` with `nu(E) >= eps`. If `n` is large, we can choose `w >= w_0` and the place of `V_0` such that `V_0` contains all places within distance `r` of `I` and `|V_0| <= 2n`. Do the construction and let the automaton run freely for one more step. Then the state on `I` has the law `nu`, since `nu` is stationary. So `E` has probability `nu(E) >= eps`. Let `F_0 = 4 eta n/eps`. By Markov's inequality `F > F_0` has probability at most `eps/2`. With Lemma 1

`eps/2 <= Prob(E and F <= F_0) <= p^(-(2r+1)F_0) mu(E) = exp(eps n/2) mu(E)`.

So `mu(E) >= (eps/2) exp(-eps n/2) >= exp(-eps n)` for large `n`. How large `n` has to be depends on `eps` and the constants of `nu` and the rule only.

**The relative entropy.** Fix the extra randomness in Lemma 1. The logarithm of the density there is at most `(2r+1)q F`. So the relative entropy of the path just before the changes with respect to the free process with the start `mu` is at most `(2r+1)q` times the mean of `F`. By convexity this stays true if we average over the extra randomness. At the end the free process has the law `mu` on `I`. In the construction the state on `I` at the end is a part of the path and has the law `nu`. And relative entropy does not grow if one looks at a part of the path only. So `D_I(nu|mu) <= (2r+1)q · 2 eta n = eps^2 n/4 <= eps n`. This completes part 1. []

## 6. Proof of part 2

Let `A` be an event on an interval `J_0` with `mu(A) ≠ nu(A)`. We may assume `nu(A) = mu(A) + 3h` with `h > 0`; otherwise take the complement of `A`. For each `t` let `f(x) = P_t(x,A)`. It depends on `x` on an interval `I` of length `n = |J_0| + 2rt` only. Let `E = {f >= mu(A) + h}`.

The `nu`-mean of `f` is `nu(A) = mu(A) + 3h`, and `f <= 1`. So `nu(E) >= 2h`. On `E` we have `|f - mu(A)| >= h`, so `m_t >= h mu(E)`. By part 1, for every `eps` in `(0, 2h]` and all large `t`,

`m_t >= h mu(E) >= h exp(-eps(|J_0| + 2rt))`.

And `m_t <= 1`. So `(1/t) log m_t -> 0`. ∎

If `mu` satisfied the bound in (Fb) for the window `J_0`, with any constant in place of `C exp(b|J_0|)` and any rate `g' > 0`, then `m_t = 2( mu(B and A_t) - mu(B)mu(A_t) )` with `B = {f > mu(A)}` would be at most a power of `t` times `exp(-g't)`. This is excluded.
