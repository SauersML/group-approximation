---
rg: 2
id: two-phases-on-a-line-are-not-both-almost-fast-proof
kind: route
title: "A Cantor set whose holes take a share that shrinks from scale to scale, with an infinite sum"
target: two-phases-on-a-line-are-not-both-almost-fast
requires:
  - a-line-has-at-most-one-fast-phase
---

Setting and notation as in `two-phases-on-a-line-are-not-both-almost-fast`. `q = log(1/p)`. "Distance" of two laws is total variation distance. "Free" means: by the rule of the automaton. The plan is the one of `a-line-has-at-most-one-fast-phase-proof`; the first lemma is taken from there, the others are proved again, since the constants now have to be followed from scale to scale.

Let `f_0(t) = (log(t+3))^beta` for `t >= 0`. It is at least 1 and does not decrease, and `t/f_0(t)` increases, since `beta < 1 < log(t+3)`. *Constants* `c_1, c_2, ...` and `D, D_1, ...` depend only on `beta, r, p, |𝒜|, C, b, g`.

**(N)** By stationarity `nu(x_W)` is a mean, over states at the time before, of products of `|W|` factors in `[p,1]`. So if `S` is a set of `u` places in `W`, then `nu(x_W) >= p^u nu(x_(W without S))`.

## 1. Changes by hand have a price

**Lemma 1** (Lemma 1 of `a-line-has-at-most-one-fast-phase-proof` and its proof). Let `X` be the free process with the start `mu`, except that at finitely many times some letters of the state are changed by hand. Which ones, and into what, may depend on the past and on extra randomness, which is independent of the start and of the noise of the automaton. Let `F` be the total number of changed letters, and `E` an event about the state at a time later than the last change. Then for every `F_0 >= 0`

`Prob(E and F <= F_0) <= p^(-(2r+1)F_0) mu(E)`.

And for fixed extra randomness the path of the states just before the changes has a density of at most `p^(-(2r+1)F)` with respect to the free process with the start `mu`.

## 2. Holes close

**The pattern.** Let `w` be a positive integer and `H = H(w) = ceil( (6rq/g) f_0(w^2) )`. `V` is a union of `N` disjoint intervals, no two of them adjacent. Each of them is cut into *islands* of length at least `Hw` with *holes* of length `w` between them, beginning and ending with an island. `V^-` is the union of all islands. Put `s = ceil( (3qw/g) f_0(w^2) )`.

**Lemma 2.** Let `T*` and `l` be positive integers and `T* <= w`, and let `w >= c_1`. Start the free process with a law `λ` whose restriction to `V^-` is `nu`; elsewhere anything is allowed. Let `s <= t <= s + T*`, let `J` be an interval of length at most `l`, and suppose that all places within distance `rt` of `J` lie in ONE of the `N` intervals of `V`. Then the distance between the law at time `t` and `nu` on `J` is at most

`d = 2C (l + w^3)^C exp( (b+q)(l + 2r + 2rT*) - qw )`.

*Proof.* Let `c_1` be so large that `s + T* <= w^2` and `2rw^2 <= w^3` for `w >= c_1`. Let `I'` be the interval of all places within distance `rt` of `J`, and `L <= l + 2rt` its length. Let `z` be the number of places of `I'` in holes. If `I'` meets `i >= 2` holes, it contains the `i-1` islands between them, so `L >= (i-1)Hw`. Hence `z <= iw <= w + L/H`, also for `i = 0, 1`. Since `2rt <= (6rqw/g) f_0(w^2) + 2r(1+T*) <= Hw + 2r(1+T*)`, we get `z <= 2w + l + 2r(1+T*)`.

The density of `λ` with respect to `nu` on `I'` is at most `p^(-z)`: on the one hand `λ(x_(I')) <= nu(x on I' ∩ V^-)`, on the other hand `nu(x_(I')) >= p^z nu(x on I' ∩ V^-)` by (N).

Let `A` be an event on `J`. The function `f(x) = P_t(x,A)` depends on `x` on `I'` only. Its `nu`-mean is `nu(A)`, and the `nu`-mean of `|f - nu(A)|` is `2( nu(B and A_t) - nu(B)nu(A_t) )` with `B = {f > nu(A)}`. So by (Fs) the probability of `A` at time `t` differs from `nu(A)` by at most `p^(-z) 2C L^C exp(bl) exp(-g t/f_0(t))`. Here `t >= s` and `f_0(t) <= f_0(w^2)`, so `g t/f_0(t) >= 3qw`. And `L <= l + w^3`. []

## 3. Coupling, with constants

**Lemma 3.** There is a constant `D` with the following property. For every `e` in `(0,1)` there are positive integers `T*, l`, a number `C* >= 1` and `delta > 0` with

(1) `T*, l, C*, 1/delta <= exp( D (1 + log(2/e))^D )`,

such that the following holds. Let `K_0` be a union of `N` disjoint intervals. Let `X_0, X_1, ...` be the free process with some start, such that for all `0 <= t <= T*` and all intervals `J` of length at most `l` that lie in one of the `N` intervals of `K_0` the distance between the law of `X_t` and `nu` on `J` is at most `delta`. Then, using the path `X_0, ..., X_(T*)` and extra randomness, one can choose a state `U` with the law `nu` such that on average at most `e|K_0| + C* N` places of `K_0` have different letters in `U` and `X_(T*)`.

*Proof.* **Typical states forget on blocks.** Let `kappa = g/(2(log|𝒜| + b))`, `h_T = floor( kappa T/f_0(T) )` and `l_T = h_T + 2rT`. Let `phi_(T,y)(x)` be the distance between `P_T(x, .)` and `nu` on the block `[y, y+h_T)`. It depends on `x` on `[y - rT, y + h_T + rT)` only. For each word `v` on the block the `nu`-mean of `|P_T(x,v) - nu(v)|` is at most `2C l_T^C exp( b h_T - gT/f_0(T) )`, as in Section 2. There are `|𝒜|^(h_T)` words. So the `nu`-mean of `phi_(T,y)` is at most

`tau_T = C l_T^C exp( -gT/(2f_0(T)) )`.

Let `T` be so large that `kappa T/f_0(T) >= 2`. Then `h_T >= kappa T/(2f_0(T))`, and since `l_T <= (kappa+2r)T`, we have `h_T/l_T >= kappa'/f_0(T)` with `kappa' = min( 1/2, kappa/(2(kappa+2r)) )`.

**Stages.** Take `m` and integers `T_1 > T_2 > ... > T_m` with `T_(j+1) <= a T_j`; they are chosen below. Let `f_1` be a number with `f_1 >= f_0(T_1)`. Let `s_j = T_1 + ... + T_j`, `T* = s_m`, `l = max(l_(T_1), 1)`. Let `U_0` have the law `nu`, independent of `X`. We construct `X` and `U` at the times `s_1, ..., s_m` such that each of the two, given the past of both, moves freely. So `U_(s_j)` always has the law `nu`. Given the past of both, `U_(s_j)` can be drawn after `X_(s_j)`, with extra randomness, and the later steps of `X` do not depend on it given the path of `X`. We also construct sets `G_j` in `K_0`, each a union of disjoint *good intervals*, on which `X` and `U` agree at time `s_j`. `G_0` is empty.

Stage `j`. Write `T = T_j`. The *pieces* are

- each good interval of `G_(j-1)`, shortened by `rT` places at both ends (if something is left);
- in each gap, all blocks `[y, y+h_T)` with `y` in `l_T Z` for which `[y - rT, y + h_T + rT)` lies in the gap. A *gap* is a maximal interval without places of `G_(j-1)` in one of the `N` intervals of `K_0`.

Given the states at time `s_(j-1)`, the letters at time `s_j` on different pieces are independent, for `X` as well as for `U`, since they depend on disjoint sets of places. On a shortened good interval the two laws are equal; we let `X` and `U` agree there. On a block the two laws have distance at most `phi_(T,y)(X) + phi_(T,y)(U)`, states at time `s_(j-1)`; we use the best coupling. The letters outside the pieces are filled in with the right conditional laws, for `X` and `U` independently. `G_j` consists of the shortened good intervals and of the blocks on which `X` and `U` agree.

**Counting.** Let `zeta_j` be the mean number of places of `K_0` outside `G_j`. So `zeta_0 = |K_0|`.

- *Not covered by blocks.* A gap of length `u` contains at least `(u - 2l_T)/l_T` blocks. So they leave at most `(1 - kappa'/f_1)u + 2l_T` places uncovered.
- *Blocks that fail.* At most `|K_0|/l_T` of the intervals `[y - rT, y + h_T + rT)` with `y` in `l_T Z` lie in one of the intervals of `K_0`, whatever happened before. For each of these `y` the probability that it belongs to a block of stage `j` and that this block fails is at most the mean of `phi_(T,y)(X) + phi_(T,y)(U)`, so at most `2 tau_T + delta`. A failed block costs `h_T` places. Together this is at most `|K_0|(2 tau_T + delta)`.
- *Number of gaps.* A good interval in `G_(j-1)` was a block at some stage `i <= j-1`, of length at least `kappa T_i/(2f_0(T_i))`, and has since lost at most `2r(T_(i+1) + T_(i+2) + ...) <= 4raT_i` places, for `a <= 1/2`. Let `a <= kappa/(16r f_1)`. Then its length is at least `kappa T_i/(4f_1) >= kappa T_(j-1)/(4f_1)`. So for `j >= 2` there are at most `4f_1|K_0|/(kappa T_(j-1))` good intervals, and at most `N` more gaps than good intervals. For each good interval we count `2l_(T_j)` places for one gap and `2rT_j` for the shortening, together at most `(2kappa + 6r)T_j`. So this costs at most `c_2 a f_1|K_0| + 2lN` places, with `c_2 = (4/kappa)(2kappa + 6r)`. For `j = 1` there are no good intervals, and there are at most `N` gaps.

So `zeta_j <= (1 - kappa'/f_1) zeta_(j-1) + |K_0|( c_2 a f_1 + 2 tau_(T_j) + delta ) + 2lN`, and

`zeta_m <= exp(-m kappa'/f_1)|K_0| + (f_1/kappa')( |K_0|( c_2 a f_1 + 2 max_j tau_(T_j) + delta ) + 2lN )`.

**Choice of the constants.** Write `Y_0 = log(2/e)`. Let `Y = D_1 (1+Y_0)^(D_2)` with `D_2 = 3/(1-beta)` and a constant `D_1 >= 1` that is chosen at the end, and `f_1 = (Y+2)^beta`. Put

- `m = ceil( (f_1/kappa') log(4/e) )`,
- `a = min( 1/2, kappa/(16r f_1), kappa' e/(4c_2 f_1^2) )`,
- `delta = kappa' e/(4f_1)` and `C* = max(1, 2l f_1/kappa')`,
- `T_m = ceil( D_3 (log(f_1/e) + 1)^2 )`, and `T_j = ceil(T_(j+1)/a)` for `j = m-1, ..., 1`.

With `D_3` large enough we have for all `T >= T_m` that `kappa T/f_0(T) >= 2` and `2 tau_T f_1/kappa' <= e/4`. For `tau_T <= c_3 exp(-c_4 T^(1/2))`, since `f_0(T) <= c_5 T^(1/4)`.

*We may use `f_1`.* We need `f_0(T_1) <= f_1`. This is true if `log T_1 <= Y`, since `log(T_1+3) <= log T_1 + 2`. Now `T_j <= 2T_(j+1)/a`, so `log T_1 <= log T_m + m log(2/a)`. Here `log(2/a) <= c_6 (1 + Y_0 + log f_1)`, `m <= c_6 f_1 (1+Y_0)` and `log T_m <= c_6(1 + Y_0 + log f_1)`. So `log T_1 <= c_7 f_1 (1+Y_0)(1 + Y_0 + log f_1)`. With `f_1 = (Y+2)^beta` and `1 + Y_0 <= Y^(1/D_2) = Y^((1-beta)/3)` the right side is at most `c_8 Y^(beta + 2(1-beta)/3) (1 + log Y) = c_8 Y^(1 - (1-beta)/3)(1 + log Y)`. This is at most `Y` if `Y >= D_1` and `D_1` is large. Fix such a `D_1`.

Then each of the four terms in the bound for `zeta_m` that contain `|K_0|` is at most `(e/4)|K_0|`, and the last one is at most `C*N`. And `T* <= 2T_1 <= 2exp(Y)`, `l <= 1 + (kappa+2r)exp(Y)`; also `C*` and `1/delta` are at most `c_9 f_1 exp(Y)/e`. This gives (1) with a suitable `D`. []

## 4. One round

**Lemma 4.** There is a constant `D_4` with the following property. Let `0 < e < 1` and `w >= Psi(e) := exp( D_4 (1 + log(2/e))^(D_4) )`. Let `V` be a pattern as in Section 2 for this `w`, in which each of the `N` intervals has length at least `(4/e)H(w)w`. Start the free process with a law whose restriction to `V^-` is `nu`. Then there is a time `t` such that, using the path up to time `t` and extra randomness, one can choose a state `U` with the law `nu` which on average differs from the state at time `t` in at most `e|V|` places of `V`.

*Proof.* Take `T*, l, C*, delta` from Lemma 3 for `e/2` in place of `e`. By (1) all of them and `1/delta` are at most `w^(1/2)/D_5` for `w >= Psi(e)`, for any constant `D_5` given before, if `D_4` is large. Also `w >= exp(D_4)`, so `w` is at least any constant given before. So `w >= c_1`, `T* <= w`, `C* + 2r(1+T*) <= w`, and the number `d` in Lemma 2 is at most `2C(2w^3)^C exp(-qw/2) <= w^(-1/2) <= delta`. Let `t = s + T*`, and let `K_0` be `V` without `rt` places at both ends of each of its `N` intervals. By Lemma 2 the process from time `s` on satisfies the assumption of Lemma 3. So `U` can be chosen such that on average at most `(e/2)|K_0| + C*N` places of `K_0` differ. There are at most `2rtN` other places in `V`. And `2rt <= Hw + 2r(1+T*)`, so together these are at most `(e/2)|V| + N( Hw + C* + 2r(1+T*) ) <= (e/2)|V| + 2HwN`. Since `N <= |V| e/(4Hw)`, this is at most `e|V|`. []

## 5. Many scales: proof of part 1

**The scales.** Let `e_i = 1/i^2` for `i >= 2`, let `w_2 = W_0` and `w_(i+1) = 4i^2 w_i`, and `H_i = H(w_i)`. Here `W_0` is a constant that is so large that `w_i >= Psi(e_i)` for all `i >= 2`. There is such a constant: `log w_i >= log W_0 + i - 2`, and `log Psi(1/i^2)` is at most a constant times a power of `log(2i^2) + 1`. We have `log w_i <= c_10 i log i`. So `H_i <= c_11 (i log i)^beta`, and `H_i` does not decrease.

**The Cantor set.** Let `V_0` be an interval of length `n_0`, and let `k` be the largest number with `H_k w_(k+1) <= n_0`; let `n_0` be so large that `k >= 4`. Then `n_0 < H_(k+1) w_(k+2)`, so `log n_0 <= c_12 k log k`, and so `k >= c_13 log n_0/loglog n_0`.

Put `V_(k+1) = V_0`. For `i = k, k-1, ..., 2` let `V_(i+1)` be a union of disjoint intervals, no two of them adjacent, each of length at least `H_i w_(i+1) = 4i^2 H_i w_i`. Cut from each of them, from the left, one after the other islands of length `H_i w_i` and holes of length `w_i`, as long as what remains after the hole has length at least `H_i w_i`; what remains at the end is the last island. This is a pattern as in Section 2 with `w = w_i`. Let `V_i = (V_(i+1))^-` be the union of its islands. They have length at least `H_i w_i >= H_(i-1) w_i`, so one can go on with `i-1`.

An interval of length `u >= 4i^2 H_i w_i >= 16 H_i w_i` gets at least `(u - H_i w_i)/((H_i+1)w_i) - 1 >= u/(4H_i w_i)` holes. So

`|V_i| <= (1 - 1/(4H_i)) |V_(i+1)|`.

**The construction.** Start the automaton with the law `mu`. At time 0 change the letters on `V_2` by hand into a sample of `nu`, independent of everything. Then do the rounds `i = 2, 3, ..., k`, each with fresh extra randomness. At the beginning of round `i` the state has exactly the law `nu` on `V_i = (V_(i+1))^-`. Let the automaton run freely for the time in Lemma 4, for `V = V_(i+1)`, `w = w_i`, `e = e_i`, and change the state on `V_(i+1)` by hand into the state `U` of the lemma. The lengths of the intervals of `V_(i+1)` are at least `(4/e_i)H_i w_i`, as the lemma asks. On average this changes at most `e_i|V_(i+1)|` letters. After round `k` the state has the law `nu` on `V_0`.

**The number of changes.** The mean of `F` is at most `|V_2| + sum_(2 <= i <= k) i^(-2)|V_(i+1)|`. For `i <= k/2`

`|V_(i+1)| <= n_0 exp( - sum_(k/2+1 <= j <= k) 1/(4H_j) ) <= n_0 exp( -c_14 k/(k log k)^beta ) <= n_0/k`

if `k` is large, since `beta < 1`; and `|V_2|` is not larger. The sum of `i^(-2)` over `i >= 2` is at most 1, and over `i > k/2` it is at most `4/k`. So the mean of `F` is at most `6n_0/k <= c_15 n_0 loglog n_0/log n_0`.

**End.** Let `I` be an interval of length `n`, and let `V_0` be the interval of all places within distance `r` of `I`; so `n_0 = n + 2r`. Do the construction and let the automaton run freely for one more step. Then the state on `I` has the law `nu`, since `nu` is stationary. Let `Q_n = c_16 n loglog n/log n` be a bound for the mean of `F` for large `n`.

*Relative entropy.* For fixed extra randomness the logarithm of the density in Lemma 1 is at most `(2r+1)qF`. So the relative entropy of the path with respect to the free process with the start `mu` is at most `(2r+1)q` times the mean of `F`, and by convexity this stays true after averaging over the extra randomness. At the end the free process has the law `mu` on `I`, and the state of the construction on `I` is a part of the path and has the law `nu`. Relative entropy does not grow if one looks at a part of the path only. So `D_I(nu|mu) <= (2r+1)q Q_n`.

*Events.* Let `nu(E) >= eps`, and `F_0 = 2Q_n/eps`. By Markov's inequality `F > F_0` has probability at most `eps/2`. With Lemma 1

`eps/2 <= Prob(E and F <= F_0) <= p^(-(2r+1)F_0) mu(E)`, so `mu(E) >= (eps/2) exp( -2(2r+1)q Q_n/eps )`.

This is part 1 with `K = 2(2r+1)q c_16`. []

## 6. Proof of part 2

Let `A` be an event on an interval `J_0` with `mu(A) ≠ nu(A)`. We may assume `nu(A) = mu(A) + 3h` with `h > 0`; otherwise take the complement of `A`. For each `t` let `f(x) = P_t(x,A)`. It depends on `x` on an interval `I` of length `n = |J_0| + 2rt` only. Let `E = {f >= mu(A) + h}`. The `nu`-mean of `f` is `nu(A) = mu(A) + 3h`, and `f <= 1`, so `nu(E) >= 2h`. On `E` we have `|f - mu(A)| >= h`. By part 1

`m_t >= h mu(E) >= h^2 exp( -(K/(2h)) n loglog n/log n )`.

For large `t` we have `n <= 3rt`, and `x loglog x/log x` increases for large `x`. So `m_t >= exp( -K' t loglog t/log t )` for a suitable `K'`, which depends on `A`, and all large `t`.

Suppose that `mu` satisfies the bound (Fs) for the window `J_0`, with some `beta' < 1`, some `g' > 0` and any constant in place of `C exp(b|J_0|)`. Then `m_t = 2( mu(B and A_t) - mu(B)mu(A_t) )` with `B = {f > mu(A)}`, an event on an interval of length `n`, would be at most a power of `t` times `exp( -g' t/(log(t+3))^(beta') )`. This is smaller than the lower bound for large `t`, since `(log t)^(beta') loglog t/log t -> 0`. So `mu` is not `beta'`-fast. ∎

## Remark: where `beta < 1` is used

Three times: in Lemma 3, where `log T_1 <= Y` needs a power of `Y` below 1; in the bound `n_0/k` for the Cantor set; and at the end of Section 6. For `beta = 1` (a rough count, not a proof) the sum of `1/H_j` still tends to infinity along suitable scales, but the share that is left is then only a power of `1/loglog n`, and Section 6 would need less than `1/log n`.
