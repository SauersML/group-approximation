---
rg: 2
id: a-rate-for-rivals-of-a-fast-phase-proof
kind: route
title: "A Cantor set with a fixed ratio of scales: a small share of wrong places heals like a hole, and only rare bad cells are corrected by hand"
target: a-rate-for-rivals-of-a-fast-phase
requires: []
---

Setting and notation as in `a-rate-for-rivals-of-a-fast-phase`. `P_t(x, .)` is the law at time `t` from the start `x`. We use Lemma 1 of `a-line-has-at-most-one-fast-phase-proof`, and repeat its short proof:

**Changes by hand have a price.** *Run the automaton from the start `mu` and change letters by hand at finitely many times; the changes may depend on the past path and on extra randomness, which is independent of the start and of the noise. Let `F` be the number of changed letters and `E` an event about the state at least one step after the last change. Then `Prob(E and F <= F_0) <= p^(-(2r+1)F_0) mu(E)`.*

*Proof.* Fix the extra randomness, and look at the path of the states just before the changes; the changed states are functions of it. A change of `u` letters concerns at most `(2r+1)u` letters of the next state, and the probability of each of these changes by a factor of at most `1/p`. So where `F <= F_0`, the law of this path has a density of at most `p^(-(2r+1)F_0)` with respect to the free process with the start `mu`. In the free process `E` has probability `mu(E)`. Now average over the extra randomness. []

**Why `g <= 2rq`.** Every start has on an interval of `|J| + 2rt` places a density of at most `p^(-(|J|+2rt))` with respect to `nu`. For `g > 2rq` Lemma A below shows that every start tends to `nu`, and there is no other stationary measure.

## 0. Constants, in the order of their choice

1. `d`, `R`, `s*` as in the claim. `s* >= 1/2`.
2. `e' <= 1/2` with `om(e') := H(e') + e'(q + log|𝒜|) <= g/(40r)`, where `H` is the binary entropy with natural logarithms.
3. The coupling of Section 2 for `e'`: times `T_1 > ... > T_j*` with sum `T`, a reach `w`, and a length `c_*`.
4. `M` with `R^(-M/4) <= s*/2`, then `β = ceil(4r(2M+1)/g)`.
5. `N`, large depending on all this. Scales `n_1 in [N, RN)`, `n_(k+1) = R n_k`, `W = n_(m+1) = R^m n_1`.

Further: holes `δ_k = round(d n_k)`; waiting times `s_k = ceil(5(q/g)d n_k)`, `t_k = s_k + T`; `u_k = ceil(β log n_k)`; for each `k` the line is cut into *cells* of length `c_k = ceil(n_k^(1/2))`. "Large `n`" means `n >= N`. No bound depends on the number `m` of scales.

## 1. Local laws from a density

**Lemma A.** Let the start have on the interval `I` of all places within distance `rt` of `J` a density of at most `Θ` with respect to `nu`. Then for every event `A` on `J` the mean of `|P_t(x,A) - nu(A)|` over the start is at most `2ΘC|I|^C exp(b|J| - gt)`.

*Proof.* Under `nu` this mean is twice the covariance of `A_t` with the event `P_t(x,A) > nu(A)`. []

## 2. A coupling in which "wrong" is a local matter

**Lemma B.** For `e'` there are constants `T, w, c_*` and the following construction. Let `X` be a free run and `U` a run with the law `nu`, at time `s` independent of each other. One can continue `U` with the help of `X` and fresh randomness up to `s+T`, and mark places as *right* or *wrong*, such that

- (i) `U` is a free run, and `X` stays a free run with its own noise;
- (ii) at right places `X = U` at time `s+T`;
- (iii) whether `y` is wrong is a function of `X` and `U` at time `s` on `[y-w, y+w]` and of noise attached to `[y-w, y+w]`; the noise is independent for different places;
- (iv) if both states at time `s` have the law `nu`, and `π_y` is the probability that `y` is wrong, then the sum of `π_y` over every interval of length `c >= c_*` is at most `(e'/4)c`.

*Proof.* Let `κ = g/(2(b + log|𝒜|))`, `ℓ_j = floor(κT_j)`, `L_j = ℓ_j + 2rT_j`. Grid `j` consists of blocks of length `ℓ_j` at distance `2rT_j`, so with period `L_j`, in any fixed position. Stage `j` lasts `T_j` steps. Let `G_(j-1)` be the set of right places at its beginning, `G_0` empty.

*Kept:* `G'` = all places whose `rT_j`-neighbourhood lies in `G_(j-1)`. *New:* all blocks of grid `j` whose `rT_j`-neighbourhood does not meet `G_(j-1)`. The cones of dependence of `G'` and of the new blocks are pairwise disjoint, and they are fixed by what is known at the beginning of the stage.

`X` runs with its own independent noise. In the cone of `G'`, `U` uses the same noise. In the cone of a new block `U` gets a value on the block by the best coupling with the value of `X`, given both present states, and then noise with the right conditional law. Elsewhere it gets fresh noise. After averaging over the noise of `X` in the same cone, the noise of `U` has in each cone its product law, and different cones use different noise. So `U` is a free run. `G_j` consists of `G'` and of the new blocks on which the values agree. This gives (i) and (ii). The randomness used for the coupling on a block is attached to the first place of the block. One stage reaches at most `2L_j` places far, which gives (iii) with `w` the sum of the `2L_j`.

*(iv).* Let `φ_(T,y)(x)` be the total variation distance between `P_T(x, .)` and `nu` on `[y, y + floor(κT))`. By Lemma A with `Θ = 1`, added up over all words, its `nu`-mean is at most `τ_T`, a power of `T` times `exp(-gT/2)`, for every `y`. Let the ratios `T_(j+1)/T_j` be so small that each component of `G_(j-1)` has length at least `ℓ_(j-1)/2`; it is an earlier block that has lost less than half of its length.

Let `Z` be an interval of length `c`, and let `λ_j` be the mean number of places of `Z` outside `G_j`; `λ_0 = c`. At most `2c/ℓ_(j-1) + 2` components of `G_(j-1)` meet `Z`, so `Z` without `G_(j-1)` has at most `2c/ℓ_(j-1) + 3` components; for `j = 1` it is one.

- In a component of length `u` lie at least `(u - 2L_j)/L_j` whole periods of the grid; a period is a block with the `rT_j` places on both sides of it. Their blocks are new. So at most `(1 - ℓ_j/L_j)u + 2L_j` places are not in new blocks.
- Shortening costs at most `2rT_j` places for each component of `G_(j-1)` that meets `Z`.
- At most `c/L_j + 2` blocks of the grid meet `Z`. Each of them, if it is new, fails with probability at most the mean of `φ(X) + φ(U)`, that is `2τ_(T_j)`. Here we use that both states have the law `nu` at all times. So the mean number of places in failed blocks is at most `2τ_(T_j)(c + 2ℓ_j)`.

`ℓ_j/L_j` is bounded below by a constant `κ' > 0`. Together

`λ_j <= (1-κ')λ_(j-1) + ( 2τ_(T_j) + (4L_j + 4rT_j)/ℓ_(j-1) ) c + const_j`,

without the second fraction for `j = 1`; `const_j` depends on the `T_j` only. Choose the number `j*` of stages with `(1-κ')^(j*) <= e'/16`, then the ratios `T_(j+1)/T_j` so small that the fractions add up to at most `e'/16`, then `T_(j*)` so large that the `2τ` add up to at most `e'/16`. So `λ_(j*) <= (3e'/16)c + const <= (e'/4)c` for `c >= c_*`. []

**How `U` is used with changes by hand.** Draw `U` and the marks from their conditional law, given the path of `X` up to `s+T`, with extra randomness that is independent of the start and of the noise of `X`. The joint law is the same, and the later noise of `X` is independent of it. So the price lemma applies to changes that use `U`.

## 3. One round

**Definition.** Let `V` be a union of intervals ("islands"). The law of a state `Y` is *admissible* for `V` with cells of length `c` if there is a sample `U°` of `nu` such that, always, in each cell at most `(e'/2)c` places of `V` have `Y ≠ U°`. Nothing is asked outside `V`.

**Lemma C (density).** If `Y` is admissible for `V`, then on every interval `I` with `|I| >= 2c` its law has with respect to `nu` a density of at most `exp(om(e')|I| + q z)`, where `z` is the number of places of `I` outside `V`.

*Proof.* On `I ∩ V` there are at most `(e'/2)(|I| + 2c) <= e'|I|` differences. So `P(Y = y on I)` is at most the probability that `U°` is on `I ∩ V` one of the words that differ from `y` in at most `e'|I|` places. There are at most `exp(|I|(H(e') + e' log|𝒜|))` of them. By stationarity, changing one letter changes `nu` by a factor of at most `1/p`. And `nu(y on I) >= p^z nu(y on I ∩ V)`. []

**Lemma D (one round).** Let `n = n_k` be large. Let `S` be a disjoint union of blocks; different blocks have distance at least `δ_k`, and each block consists of islands of length `n` with holes of length `δ_k` between neighbours. `V_k` is the union of the islands. Let the state be admissible for `V_k` with cells of length `c_(k-1)` (for `k = 1`: equal to a sample of `nu` on `V_1`, so admissible with cells of every length), and let it run freely for the time `t_k`. Then a sample `U` of `nu` and marks "right" and "wrong" can be chosen from the path and extra randomness, with `X = U` at right places at time `t_k`, such that each cell of length `c_k` at distance at least `1.3n` from the complement of `S` contains more than `(e'/2)c_k` wrong places with probability at most `n^(-M/4)`.

*Proof.* Fix such a cell `Z` and write `c = c_k`.

*Local laws.* Let `J'` be an interval of length at most `(log n)^2` within distance `(log n)^2` of `Z`, and let `s_k - u_k <= s <= s_k`. The interval `I` of all places within distance `rs` of `J'` lies inside one block, since `rs_k <= 1.25n + r`. It meets at most `|I|/n + 2` holes. By Lemma C the density at the beginning is at most `exp(om(e')|I| + q δ_k(|I|/n + 2))` on `I`. Up to terms of order `(log n)^2` we have `s = 5(q/g)dn` and `|I| = 2rs = 2.5n`. So this exponent minus `gs` is at most

`qdn(2 + 10rqd/g + 10r om(e')/g - 5) + o(n) <= qdn(2 + 5/2 + 1/4 - 5) + o(n) = -qdn/4 + o(n)`.

By Lemma A, added up over all words on `J'`, of which there are at most `exp(log|𝒜| (log n)^2)`, the law of `X` at time `s` on `J'` is within `exp(-qdn/5)` of `nu`. *This is all that is used about the state at the beginning. No independence is needed there, so corrections made in earlier rounds do no harm.*

*Coupling.* At time `s_k - u_k` start a run `U` with the law `nu`, independent of everything. From `s_k` on use Lemma B. Let `ξ_y = 1(y wrong) - π_y`.

*Moments.* Let `D = 2ru_k + 2w + 1`. In the mean of `(sum over y in Z of ξ_y)^(2M)` consider a tuple `(y_1, ..., y_2M)`.

(a) *Some `y_i` has distance more than `D` from all others.* Given both states at time `s_k - u_k`, `ξ_(y_i)` is independent of the others, by (iii) and since the cones are disjoint. So the mean of the product is at most the mean of the absolute value of the conditional mean of `ξ_(y_i)`, given `X` and `U` at time `s_k - u_k`. This is at most the mean of the two total variation distances between `P_(u_k)(x, .)` and `nu` on `[y_i - w, y_i + w]`, for `x` from `X` and from `U`. For `U` it is at most a constant times a power of `log n` times `exp(-g u_k)`, by Lemma A. For `X` it is the same up to `exp(-qdn/5)`, by the local laws at time `s_k - u_k` on the interval of length `2w + 1 + 2ru_k <= (log n)^2` around `y_i`. Since `g u_k >= 4r(2M+1) log n`, the mean is at most `n^(-2M)` for large `n`. There are at most `c^(2M) <= n^(2M)` such tuples. Together they give at most 1.

(b) *Every `y_i` has another one within distance `D`.* Then the tuple falls into at most `M` groups. Since `D <= c`, there are at most `C_M c^M D^M` such tuples.

So the moment is at most `C'_M (c log n)^M`. By Markov's inequality the sum of the `ξ_y` exceeds `(e'/4)c` with probability at most `C''_M (log n / c)^M <= n^(-M/4)` for large `n`, as `c >= n^(1/2)`. And the sum of the `π_y` over the cell is at most `(e'/4)c` by (iv). []

## 4. The Cantor set

`V_(m+1) = [0, W)`. Let `V_(k+1)` be a union of intervals of length `n_(k+1)`, at pairwise distances at least `δ_(k+1)`. Lengthen each by `1.3n_k + c_k` at both ends, and cover the result by a block of scale `k`, as short as possible. The block sticks out by at most `n_k + δ_k <= 2n_k` more. The blocks for different intervals stay disjoint, at distance at least `δ_k`, since `δ_(k+1) >= 20n_k - 1`. `S_k` is the union of the blocks, `V_k` the union of their islands. A block for an interval of length `Rn_k` has at most `(Rn_k + 2.6n_k + 2c_k + δ_k)/(n_k + δ_k) + 1` islands. So for large `n_k`

`|V_k| <= (1/(1+d) + 5/R)|V_(k+1)| = s*|V_(k+1)|`, and `|V_1| <= (s*)^m W`.

**The controlled run.** Start with the law `mu`. At time 0 put a sample of `nu` on `V_1`. In round `k = 1, ..., m` wait for the time `t_k` and take `U` from Lemma D, with fresh extra randomness. In each cell of length `c_k` that meets `V_(k+1)` and has more than `(e'/2)c_k` wrong places, replace the state by `U` on the part of `V_(k+1)` in this cell. Every such cell has distance at least `1.3n_k` from the complement of `S_k`. Now the state is admissible for `V_(k+1)` with cells of length `c_k`, and the next round can begin.

The number `F` of letters changed by hand has a mean of at most

`|V_1| + sum_k 2|V_(k+1)| n_k^(-M/4) <= (s*)^m W + sum_k 2 (s*)^(m-k) W (s*/2)^(k-1) <= 9 (s*)^m W`,

since `n_k >= R^(k-1)`, `R^(-M/4) <= s*/2` and `s* >= 1/2`. And `(s*)^m = (W/n_1)^(a-1)`, so the mean of `F` is at most `9(RN)^(1-a) W^a`.

## 5. End of the proof

Let `A` be an event on an interval `J` with `mu(A) ≠ nu(A)`. We may assume `nu(A) = mu(A) + 3h` with `h > 0`; otherwise take the complement. Let `t` be large. Since `n_1` runs through all integers in `[N, RN)`, we can choose `m` and `n_1` with `|J| + 2r(t+1) <= W <= 5rt`. Shift everything so that `J` is in the middle of `[0,W)`; no bound above depends on the place. Let `f(x) = P_t(x,A)` and `E = {f >= mu(A) + h}`, for the state one step after the last possible change.

At the time of the last possible change the state is admissible for `[0,W)`. One step later the mean of `f` is the probability of `A` after `t+1` free steps from this state. By Lemma C with `z = 0` and Lemma A, with `t+1` for `t`, it is at least `nu(A)` minus a power of `W` times `exp(om(e')W - gt)`; the factor `exp(b|J|)` is a constant here. And `om(e')W <= gt/8`. So for large `t` it is at least `mu(A) + 2.5h`, and `Prob(E) >= 1.5h`. Let `F_0 = (18/h)(RN)^(1-a) W^a`. By Markov's inequality `F > F_0` has probability at most `h/2`. By the price lemma

`h <= p^(-(2r+1)F_0) mu(E)`.

So the `mu`-mean of `|f - mu(A)|` is at least `h mu(E) >= h^2 exp(-(2r+1)qF_0)`. Half of this mean is the covariance under `mu` of `A_t` and `B = {f > mu(A)}`, and `F_0 <= (18/h)(RN)^(1-a)(5rt)^a`. This is the claim. ∎

**The number 0.92.** `1 - a = log(1/s*)/log R` with `R >= 20/d` and `s* = 1/(1+d) + 5/R`. For fixed `R` it grows with `d`, so for `d <= 1/2` it is at most the value for `d = 1/2`, `log(1/(2/3 + 5/R))/log R` with `R >= 40`. This is largest near `R = 95`, with a value of about 0.072.
