---
rg: 2
id: a-line-has-at-most-one-fast-phase-in-continuous-time-proof
kind: route
title: "The Cantor set again: in continuous time the price of a changed letter is bounded in L^(1+xi) for a small xi > 0, and influence is slow except with exponentially small probability"
target: a-line-has-at-most-one-fast-phase-in-continuous-time
requires: []
---

Setting and notation as in `a-line-has-at-most-one-fast-phase-in-continuous-time`. The plan is the one of `a-line-has-at-most-one-fast-phase-proof`. Two facts used there fail in continuous time: a changed letter need not change the probability of a later event by a bounded factor, and influence has no strict maximum speed. Sections 1 and 2 replace them. Sections 3 to 7 follow the old proof and are written out.

"Distance" of two laws is total variation distance. "Free" means: by the rule of the system.

**Rings and marks.** Each place rings at the times of a Poisson process with rate 1, independently of the others. At a ring at `i` the letter at `i` is drawn anew; the letter `a` has probability `pi_i(a | x) >= p`, where `x` is the state just before, and this depends only on the letters of `x` within distance `r` of `i`. The *marks* at `i` are the ring times at `i` together with independent uniform variables, one for each ring, that are used to draw the letters. The state at time `t` is a function of the start and the marks. A *path* is the start together with all marks. We fix for each `i` and `x` a division of `[0,1]` into sets of measure `pi_i(a | x)`, one for each letter `a`; a ring draws `a` if its uniform variable lies in the set of `a`.

**Constants.** `xi = 1/(4r+2)`, `th = xi/(1+xi) = 1/(4r+3)`, `K = 3^(2r+1)/p`, `c_r = 2(r+1)`. And `v` is an integer with `v >= exp(2) r(2r+1)` and `v >= gr`.

## 1. Speed

**(Sp)** Let `J` be an interval, `t > 0` and `D >= vt`. With probability at least `1 - c_r exp(-D/r)` the letters on `J` at time `t` are determined by the start and the marks at the places within distance `D` of `J`: they stay the same if the start and the marks elsewhere are changed in any way.

*Proof.* Let `i` be in `J` and `D' >= D` its distance to the nearest place that is farther than `D` from `J`. If the letter at `i` depends on something at distance `D'` or more, there is a chain of rings, backward in time, at places `i = i_0, i_1, i_2, ...` with steps of at most `r` that gets that far. We follow it only until it leaves the places within distance `D` of `J` for the first time, so whether it exists depends on the marks at these places only. So its first `k` steps exist, with `k` the smallest integer `>= D'/r`. The mean number of such chains with `k` steps in the time `t` is `((2r+1)t)^k/k! <= (exp(1)(2r+1)t/k)^k <= (exp(1)(2r+1)tr/D')^k <= exp(-k) <= exp(-D'/r)`. The sum over `i` in `J` is at most `2 exp(-D/r) sum_(m>=0) exp(-m/r) <= 2(r+1) exp(-D/r)`. []

For `D = vt` the bound is at most `c_r exp(-gt)`.

## 2. The price of a change

**One change.** Let `u` and `x` be states that differ exactly in a finite set `W` of `z` places. Take the free path from `x`. For `i` in `W` let `t_i` be the time of the first ring within distance `r` of `i`, or 1 if there is none before 1. Choose `sig_i` uniformly in `(0, t_i)`, independently. *Insert* at each `i` in `W` a ring at the time `sig_i`, with a uniform variable drawn from the set in `[0,1]` that gives the letter `x_i` (one ring after the other, in the order of time, since this set depends on the state just before). Read the result as a path from `u`.

*From time 1 on the two paths show the same states.* For `i` in `W` the new path has the letter `x_i` from `sig_i` on, and the old one has it from the beginning, until the next ring at `i`, which comes at `t_i` or later. Now go through the old rings in the order of time. An old ring at a place `j` at a time `t` finds the same letters within distance `r` in both paths, since every `i` in `W` within distance `r` of `j` has `sig_i < t_i <= t`. So with the same uniform variable it draws the same letter in both.

*The density.* In the new path the inserted ring is the first ring at `i`, so for given `u` and `x` the old path can be recovered from the new one. The old marks have the law of free marks, whatever the start is. By the formula of Mecke for Poisson processes the law of the new path has the density `prod_(i in W) 1/(t_i pi_i)` with respect to the free path from `u`, on the set of paths that can arise, and 0 elsewhere. Here `t_i` belongs to the old path, and `pi_i >= p` is the measure of the set from which the uniform variable of the inserted ring is drawn.

*Its size.* Let `De` be this density. The mean of `De^(1+xi)` under the free law from `u` is the mean of `De^(xi)` under the law of the new path. Let `first_j` be the first ring time at `j` in the old path, or 1 if it is larger. The `first_j` are independent, and `t_i` is the smallest `first_j` with `|j-i| <= r`. So `t_i^(-xi)` is at most the product of the `first_j^(-xi)` with `|j-i| <= r`. In the product over all `i` in `W` each `j` occurs at most `2r+1` times, and at most `(2r+1)z` places `j` occur. Since `xi(2r+1) = 1/2`, and the mean of `first_j^(-1/2)` is at most `2 + 1`,

(1) `mean of De^(1+xi) <= p^(-xi z) 3^((2r+1)z) <= K^((1+xi)z)`.

**Lemma 0.** Let `x` and `u` be random states, on one probability space, that differ in at most `z` places, all in a fixed finite set. Let `f` be a function with values in `[0,1]` of the state at time 1, and `c` in `[0,1]`. Then

`mean of |f(x_1) - c| <= K^z ( mean of |f(u_1) - c| )^th`,

where `x_1` and `u_1` are the states at time 1 of the free processes from `x` and from `u`.

*Proof.* For fixed `x, u` the law of `x_1` has a density with respect to the law of `u_1`, and by (1) its norm in `L^(1+xi)` is at most `K^z`, since passing from paths to states at time 1 does not increase the norm. The exponent conjugate to `1+xi` is `1/th`. So Hölder's inequality gives the claim for fixed `x, u`, since `|f-c|^(1/th) <= |f-c|`. Then take the mean over `(x,u)` and use that `y -> y^th` is concave. []

**Lemma 1.** Let `X` be the free process with the start `mu`, except that at fixed times `0 <= b_1 < b_2 < ... < b_k` with distances of at least 1 some letters are changed by hand, finitely many at each time. Which ones, and into what, may depend on the past, that is, on the start and on the marks so far, and on extra randomness, which is independent of the start and of the marks. Let `F` be the total number of changed letters, and `E` an event about the state at a time `>= b_k + 1`. Then for every `F_0 >= 0`

`Prob(E and F <= F_0) <= K^(F_0) mu(E)^th`.

*Proof.* Fix the extra randomness. After each change by hand insert rings as above, with the state just before the change as `u` and the state just after it as `x`. This turns the path of `X` into a path without changes by hand. It shows the same states as `X` at all times that are not within a time 1 after some `b_m`; so it shows the same states just before each change and at the time of `E`. From the new path one recovers, for `m = 1, 2, ...` in turn, the path of `X` up to `b_m`, the change at `b_m`, and the inserted rings after `b_m`, which are the first rings at the changed places. So the law of the new path has a density with respect to the free process with the start `mu`, and this density is a product `De_1 De_2 ... De_k`; on paths that cannot arise, put `De_m = 0` at the first step that is impossible, and `De = 0`, `z = 0` at all later ones. Given the past up to `b_m`, the mean of `De_m^(1+xi)` in the free process is at most `K^((1+xi) z_m)` by (1), where `z_m` is the number of letters changed at `b_m`. So in the free process the mean of the product of all `De_m^(1+xi) K^(-(1+xi) z_m)` is at most 1. On `{F <= F_0}` this shows that the mean of `(De_1 ... De_k)^(1+xi)` is at most `K^((1+xi)F_0)`. By Hölder's inequality `Prob(E and F <= F_0) <= K^(F_0) mu(E)^th`. Now average over the extra randomness. []

**Lemma 1'.** In Lemma 1 the relative entropy of the law of the state at any fixed time `>= b_k + 1` with respect to `mu` is at most `(log(K)/th)` times the mean of `F`.

*Proof.* Fix the extra randomness. Given the past up to `b_m`, the mean of `log De_m` under the law of the new path is at most `(1/xi)` times the logarithm of the mean of `De_m^xi` under this law. And the mean of `De_m^xi` under this law is the mean of `De_m^(1+xi)` in the free process. By (1) this gives at most `((1+xi)/xi) z_m log K = z_m log(K)/th`. Adding up over `m` bounds the relative entropy of the new path with respect to the free process with the start `mu`. The state at the time in question is a part of the path. By convexity the bound stays true after averaging over the extra randomness. []

## 3. Holes close

Let `H >= 1` be an integer with `H >= 6v log(K)/(th g)`. It is fixed from now on. The *pattern*: `V` is a union of `N` disjoint intervals of length `(M(H+1) + H)w` each, no two of them adjacent. Each is cut into `M+1` islands of length `Hw` with `M` holes of length `w` between them. `V^-` is the union of all islands. Put `s = ceil(3w log(K)/(th g))`.

**Lemma 2.** Let `T*` and `l` be given. There is a function `d(w) -> 0` for `w -> infinity`, depending only on `T*, l` and the constants of `nu` and the system, with the following property. Start the free process with a law `λ` whose restriction to `V^-` is `nu`; elsewhere anything is allowed. Let `s <= t <= s + T*`, let `J` be an interval of length at most `l`, and suppose that all places within distance `vt` of `J` lie in ONE of the `N` intervals of `V`. Then the distance between the law at time `t` and `nu` on `J` is at most `d(w)`.

*Proof.* Let `I'` be the interval of all places within distance `vt` of `J`, `L` its length, and `z` the number of its places in holes. We have `L <= l + 1 + 2vt <= 6vw log(K)/(th g) + c_1` with `c_1 = l + 1 + 2v(1+T*)`. If `I'` meets `i >= 2` holes, it contains the `i-1` islands between them, so `L >= (i-1)Hw`. Hence `z <= iw <= w + L/H`, also for `i = 0, 1`. So `z <= 2w + c_1`.

Let `x` have the law `λ`, and let `u` agree with `x` on `V^-` and have the law `nu`; this is possible, since `x` has the law `nu` on `V^-`. Let `x'` and `u'` be `x` and `u` with all letters outside `I'` replaced by one fixed letter. Then `x'` and `u'` differ in at most `z` places, all in `I'`.

Let `A` be an event on `J`, and `f(y) = P_(t-1)(y,A)`, for `t >= 1`. We use the same marks for `u` and `u'`.

- (a) By (Sp) the probability of `A` at time `t` from `x` and from `x'` differs by at most `c_r exp(-gt)`.
- (b) The probability of `A` at time `t` from `x'` is the mean of `f(x'_1)`. By Lemma 0 it differs from `nu(A)` by at most `K^z ( mean of |f(u'_1) - nu(A)| )^th`.
- (c) `mean of |f(u'_1) - f(u_1)|` is at most the probability that the states from `u'` and from `u` differ on `J` at time `t`, so at most `c_r exp(-gt)`. And `u_1` has the law `nu`.
- (d) Let `f'(y)` be `f` for the state `y` with all letters outside `I'` replaced by the fixed letter. By (Sp) `|f - f'| <= c_r exp(-g(t-1))`. Let `B = {f' > nu(A)}`, an event on `I'`. The `nu`-mean of `f` is `nu(A)`. So the `nu`-mean of `|f - nu(A)|` is twice that of its positive part, and this is at most `2( nu(B and A_(t-1)) - nu(B)nu(A_(t-1)) ) + 4 c_r exp(-g(t-1))`. By (Fb) this is at most `(2C L^C exp(bl) + 4c_r) exp(-g(t-1))`.

Together the distance in question is at most

`c_r exp(-gt) + K^z ( c_4 L^C exp(bl) exp(-gt) )^th` with `c_4 = exp(g)(2C + 5c_r)`.

Here `K^z exp(-th g t) <= exp( (2w + c_1) log K - 3w log K )`, and `L` is at most linear in `w`. []

## 4. Coupling

**Lemma 3.** For every `err > 0` there are an integer `T*` and numbers `l, C*` and `delta > 0`, depending only on `err` and the constants of `nu` and the system, such that the following holds. Let `K_0` be a union of `N` disjoint intervals. Let `X` be the free process with some start, such that for all `0 <= t <= T*` and all intervals `J` of length at most `l` that lie in one of the `N` intervals of `K_0` the distance between the law of `X_t` and `nu` on `J` is at most `delta`. Then, using the path of `X` up to time `T*` and extra randomness, one can choose a state `U` with the law `nu` such that on average at most `err|K_0| + C* N` places of `K_0` have different letters in `U` and `X_(T*)`.

*Proof.* **Typical states forget on blocks.** Let `kappa = g/(2(log|𝒜| + b))`, and for integers `T` let `h_T = floor(kappa T)`, `l_T = h_T + 2vT`. To a block `[y, y+h_T)` belongs the *tile* `[y - vT, y + h_T + vT)`. The *local process* of the tile uses only the start and the marks in the tile; outside the tile all letters are always one fixed letter. Let `Q_(T,y)(x, .)` be the law of its letters on the block at time `T`, and `phi_(T,y)(x)` the distance between this law and `nu` on the block. It depends on `x` on the tile only. By (Sp) the local process and the true one agree on the block at time `T` with probability at least `1 - c_r exp(-gT)`, if they use the same marks.

For a word `ω` on the block let `B_ω = {x : Q_(T,y)(x,ω) > nu(ω)}`, an event on the tile. The `nu`-mean of `phi_(T,y)` is the sum over all `ω` of the `nu`-mean of `( Q_(T,y)(x,ω) - nu(ω) )` on `B_ω`. If we replace `Q_(T,y)` by `P_T`, the sum changes by at most `2c_r exp(-gT)`. After that (Fb) bounds each term by `C l_T^C exp(b h_T) exp(-gT)`. There are `|𝒜|^(h_T)` words. So the `nu`-mean of `phi_(T,y)` is at most

`tau_T = C l_T^C exp(-gT/2) + 2c_r exp(-gT) -> 0`.

Put `kappa' = kappa/(2(kappa+2v))`. We only use `T` so large that `h_T >= max(1, kappa T/2)`; then `h_T/l_T >= kappa'`.

**Stages.** Take `m` and integers `T_1 > T_2 > ... > T_m` with `T_(j+1) <= a T_j`; `m`, `a` and the `T_j` are chosen below. Let `s_j = T_1 + ... + T_j`, `T* = s_m`, `l = l_(T_1)`. Let `U_0` have the law `nu`, independent of `X`. In stage `j`, from `s_(j-1)` to `s_j`, we choose new marks for `X` and for `U`, together, but such that each of the two sets of marks has the right law and is independent of everything before. So `X` keeps its law, and `U_(s_j)` always has the law `nu`. The marks of `U` can be drawn after those of `X`, with extra randomness. We also construct sets `G_j` in `K_0`, each a union of disjoint *good intervals*, on which `X` and `U` agree at time `s_j`. `G_0` is empty.

Stage `j`. Write `T = T_j`. A *gap* is a maximal interval without places of `G_(j-1)` in one of the `N` intervals of `K_0`. In each gap take all blocks `[y, y+h_T)` with `y` in `l_T Z` whose tile lies in the gap. The tiles and the good intervals are disjoint.

- On a good interval of `G_(j-1)`, `X` and `U` use the same marks.
- On a tile the marks of `X` and of `U` are coupled such that the two local processes, with the starts `X` and `U` at time `s_(j-1)`, agree on the block at time `s_j` with the largest possible probability. So they disagree with probability at most `phi_(T,y)(X) + phi_(T,y)(U)`.
- Marks for different good intervals and tiles, and all other marks, are independent.

`G_j` consists of all good intervals of `G_(j-1)`, shortened by `vT` places at both ends, on which `X` and `U` agree at time `s_j`, and of all blocks on which they agree at time `s_j`.

**Counting.** Let `beta_j` be the mean number of places of `K_0` outside `G_j`. So `beta_0 = |K_0|`.

- *Not covered by blocks.* In a gap of length `L_0` there are at least `(L_0 - 2l_T)/l_T` blocks. So they leave at most `(1-kappa')L_0 + 2l_T` places uncovered.
- *Blocks that fail.* At most `|K_0|/l_T` tiles with `y` in `l_T Z` lie in one of the intervals of `K_0`, whatever happened before. For each of them the probability that its block is used and fails is at most the mean of `phi_(T,y)(X) + phi_(T,y)(U)` plus `2c_r exp(-gT)`, so at most `2 tau_T + delta + 2c_r exp(-gT)`. Together this costs at most `|K_0|(2 tau_T + delta + 2c_r exp(-gT))` places.
- *Good intervals that fail.* On a good interval `X` and `U` start with the same letters and use the same marks. So by (Sp) they agree on the shortened interval with probability at least `1 - c_r exp(-gT)`. This costs at most `|K_0| c_r exp(-gT)` places on average.
- *Number of gaps.* A good interval in `G_(j-1)` was a block at some stage `i <= j-1`, of length at least `kappa T_i/2`, and has since lost at most `2v(T_(i+1) + T_(i+2) + ...) <= 4vaT_i` places, for `a <= 1/2`. Let `a <= kappa/(16v)`. Then its length is at least `kappa T_(j-1)/4`. So for `j >= 2` there are at most `4|K_0|/(kappa T_(j-1))` good intervals, and at most `N` more gaps than good intervals. Each good interval loses at most `2vT_j` places by the shortening. So the terms `2l_T` for the gaps and the shortening cost together at most `2 l N + c_2 a |K_0|` places, with `c_2 = (4/kappa)(2kappa + 6v)`. For `j = 1` there are no good intervals, and there are at most `N` gaps.

With `tau'_T = tau_T + 2c_r exp(-gT)` this gives

`beta_j <= (1-kappa') beta_(j-1) + |K_0|( c_2 a + 2 tau'_(T_j) + delta ) + 2 l N`,

`beta_m <= (1-kappa')^m |K_0| + (1/kappa')( |K_0|( c_2 a + 2 max_j tau'_(T_j) + delta ) + 2 l N )`.

Choose `m` with `(1-kappa')^m <= err/4`, then `a <= min(1/2, kappa/(16v))` with `c_2 a/kappa' <= err/4`, then `T_m` so large that `h_T >= max(1, kappa T/2)` and `2 tau'_T/kappa' <= err/4` for all `T >= T_m`, then `T_(m-1), ..., T_1`, and `delta = kappa' err/4`. Then `beta_m <= err|K_0| + C*N` with `C* = 2l/kappa'`. []

## 5. One round

**Lemma 4.** For every `err > 0` there are `w_0` and `M_0`, depending only on `err` and the constants of `nu` and the system, such that for all `w >= w_0`, `M >= M_0`, every `N` and every pattern `V` as in Section 3 the following holds. Start the free process with a law whose restriction to `V^-` is `nu`. Then there is a time `t >= 1` such that, using the path up to time `t` and extra randomness, one can choose a state `U` with the law `nu` which on average differs from the state at time `t` in at most `err|V|` places of `V`.

*Proof.* Take `T*, l, C*, delta` from Lemma 3 for `err/2` in place of `err`, and `w_0 >= C* + T* + 1` so large that `d(w) <= delta` for `w >= w_0` in Lemma 2. Let `t = s + T*`, and let `K_0` be `V` without `vt` places at both ends of each of its `N` intervals. (If nothing is left of an interval, what follows is still true.) By Lemma 2 the process from time `s` on satisfies the assumption of Lemma 3. So `U` can be chosen such that on average at most `(err/2)|K_0| + C*N` places of `K_0` differ. There are at most `2vtN` other places in `V`. Together these are at most `(err/2)|V| + c_3 w N` with `c_3 = 1 + 2v(3 log(K)/(th g) + 2)`. And `N <= |V|/(Mw)`. So `M_0 = 2c_3/err` is enough. []

## 6. Many scales: proof of part 1

Let `0 < eps < 1`. Put `eta = th eps^2/(8 log K)` and `gamma = (1 + 1/(2H))^(-1) < 1`. Choose `k` with `gamma^k <= eta/2`, then `err = eta/(2k)`, and `w_0, M_0` from Lemma 4 for this `err`.

**The Cantor set.** Let `R` be an integer with `M := RH >= M_0`, and `rho = R(H+1) + 1`. Then `(M(H+1) + H)w = H rho w`: an interval of length `H rho w` can be cut into islands of length `Hw` and holes of length `w` as in Section 3. Let `w >= w_0`, and let `V_0` be an interval of length `H rho^k w`. For `j = 1, ..., k` let `V_j = (V_(j-1))^-`, with holes of length `rho^(k-j) w`. So `V_j` is a union of disjoint intervals of length `H rho^(k-j) w`. The share that is left in one round is `(M+1)H/((M+1)H + M) <= gamma`, so `|V_k| <= gamma^k |V_0|`.

**The construction.** Start with the law `mu`. At time 0 change the letters on `V_k` by hand into a sample of `nu`, independent of everything. Then, for `j = k, ..., 1`, let the system run freely for the time in Lemma 4, for `V = V_(j-1)`, and change the state on `V_(j-1)` by hand into the state `U` of the lemma, each time with fresh extra randomness. At the beginning of each round the state has exactly the law `nu` on all islands of `V_(j-1)` together. After the last round it has the law `nu` on `V_0`; more exactly, it agrees on `V_0` with a state `U` of law `nu`. The number `F` of letters changed by hand has a mean of at most `(gamma^k + k err)|V_0| <= eta|V_0|`. The times of the changes are fixed and have distances of at least 1.

**The price.** Let `I` be an interval of length `n`, and let `E` be an event on `I` with `nu(E) >= eps`. If `n` is large, we can choose `w >= w_0` and the place of `V_0` such that `V_0` contains all places within distance `n/4` of `I` and `|V_0| <= 2n`. Do the construction and let the system run freely for one more unit of time. Compare with the free process from `U` with the same marks. Its state at the end has the law `nu`. By (Sp), with `D = n/4 >= v`, both agree on `I` with probability at least `1 - c_r exp(-n/(4r)) >= 1 - eps/4`. So `E` has probability at least `3 eps/4`. Let `F_0 = 4 eta n/eps`. By Markov's inequality `F > F_0` has probability at most `eps/2`. With Lemma 1

`eps/4 <= Prob(E and F <= F_0) <= K^(F_0) mu(E)^th`, so `mu(E) >= (eps/4)^(1/th) exp(-4 eta n log(K)/(eps th)) = (eps/4)^(1/th) exp(-eps n/2)`.

For large `n` this is at least `exp(-eps n)`. How large `n` has to be depends on `eps` and the constants of `nu` and the system only.

**The relative entropy.** Let `λ` be the law of the state on `I` at the end of this construction. By Lemma 1' its relative entropy with respect to `mu` is at most `(log(K)/th) 2 eta n = eps^2 n/4`. The law `λ` has distance at most `dis = c_r exp(-n/(4r))` from `nu` on `I`. And `mu(x_I) >= ((1 - exp(-1))p)^n` for every word `x_I`: in the last unit of time each place of `I` rings with probability `1 - exp(-1)`, independently, and then the last ring there gives the letter wanted with probability at least `p`, whatever the other marks are. So replacing `λ` by `nu` changes the mean of `-log mu(x_I)` by at most `2 dis n log(exp(1)/((exp(1)-1)p))`, and it changes the entropy by at most `dis n log|𝒜| + log 2` (continuity of the entropy, Fannes and Audenaert). For large `n` the sum of both is at most `eps n/2`. So `D_I(nu|mu) <= eps n`. This completes part 1. []

## 7. Proof of part 2

Let `A` be an event on an interval `J_0` with `mu(A) ≠ nu(A)`. We may assume `nu(A) = mu(A) + 4 chi` with `chi > 0`; otherwise take the complement of `A`. Let `f(x) = P_t(x,A)`, let `I` be the interval of all places within distance `vt` of `J_0`, and let `f'(x)` be `f` for the state `x` with all letters outside `I` replaced by one fixed letter. By (Sp) `|f - f'| <= c_r exp(-gt)`, and this is at most `chi/2` for large `t`. Let `E = {f' >= mu(A) + chi}`, an event on `I`.

The `nu`-mean of `f'` is at least `nu(A) - chi/2 >= mu(A) + 3 chi`, and `f' <= 1`. So `nu(E) >= 2 chi`. On `E` we have `f - mu(A) >= chi/2`, so `m_t >= (chi/2) mu(E)`. By part 1, for every `eps` in `(0, 2 chi]` and all large `t`, `m_t >= (chi/2) exp(-eps(|J_0| + 1 + 2vt))`. And `m_t <= 1`. So `(1/t) log m_t -> 0`. []

## 8. The other statements of the claim

**`mu` is not fast, even if the constant depends on the window in an arbitrary way.** Suppose that there are `C', g' > 0` with `|mu(B and A_t) - mu(B)mu(A_t)| <= C' L^(C') exp(-g't)` for the event `A` of Section 7 and all events `B` on intervals of length `L`. Take `B = {f' > mu(A)}`, an event on `I`, with `L <= |J_0| + 1 + 2vt`. The `mu`-mean of `f` is `mu(A)`, so `m_t` is twice the mean of the positive part of `f - mu(A)`. As in (d) of Section 3 this is at most `2( mu(B and A_t) - mu(B)mu(A_t) ) + 4c_r exp(-gt)`. So `m_t` would be exponentially small, against Section 7.

**Symmetries.** The symmetries meant are the maps of the set of states that come from a translation or a reflection of `Z`, from a permutation of the letters, or from both, and under which the rule does not change. Such a map sends events on an interval to events on an interval of the same length. So the image of a stationary measure with (Fb) is stationary and satisfies (Fb) with the same constants. If it were different from the measure itself, there would be two fast ones. This gives both consequences. ∎
