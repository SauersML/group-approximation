---
rg: 2
id: forgetting-is-the-exponent-of-a-random-traveller-proof
kind: route
title: "Put the walker back to a good place whenever a mistake comes into sight; and, in the other direction, sort the states of a machine by their weight, which falls along almost every path with the exponent F"
target: forgetting-is-the-exponent-of-a-random-traveller
requires: [finite-machines-follow-every-group-but-must-forget, finite-worlds-fool-nearly-all-or-exponentially-few]
---
**Words of the proof.** Words are read in time: `f_u = f_(s_k) ... f_(s_1)` and `[u] = [s_k] ... [s_1]` for `u = s_1 ... s_k`. The empty word is allowed. A state `x` of a machine `(X, f_s)` with stationary law `pi` is *fooled up to radius `r`* if for all words `u, v` of at most `r` letters `f_u x = f_v x` exactly if `[u] = [v]`. The machine follows `G` at level `r` if the states that are fooled up to radius `r` have weight at least `1 - 1/r`. Its forgetting is `E = sum_s mu(s) H(x | f_s x)`. `F_r` is the infimum of `E` over the machines of level `r`, and `F = sup F_r = lim F_r`; it is finite, since `F <= h`. Let `mu_0` be the smallest `mu(s)`. For each letter `s` choose a word `s*` with `[s*] = [s]^(-1)`, and let `K >= 1` be a bound for the lengths of these words. Logarithms are natural, and `H_2(p) = -p log p - (1-p) log(1-p)`.

## 1. Put back at the edge: (1 - e) F <= c_mu(e)

Fix `r`, and let `m >= r`. Let `n` be large, `Y` a world, `D` the set of its `m`-right places, and `A` the set of places from which the traveller notices nothing for `n` steps with probability at least `1 - e`. We choose `Y` such that `|A|/|Y| >= a_mu(n; m, e)/2`. (If `m`, `e` are fixed, `a_mu(n; m, e) > 0` for all `n`: a large ball of `G`, closed at the edge in any way, has such a place. So `A` is not empty.) Note that `A` is a part of `D`.

*The machine.* Choose a map `g : Y -> A` such that each place of `A` is hit by at most `ceil(|Y|/|A|) <= 2|Y|/|A|` places. On `Y` let

    f_s(x) = s x   if s x is in D,        f_s(x) = g(s x)   if not.

In the second case we say that the walker *jumps*. All values of all `f_s` are in `D`, so every stationary law `pi` lives on `D`. Choose one, and let `p` be the probability that the next move is a jump.

*Jumps are rare.* After a jump the walker is in `A`, and the letters that follow are independent of this place. So with probability at least `1 - e` there is no jump in the `n` moves that follow. Look at `n + 1` moves of the stationary walk. The events "the `i`-th of them is a jump, and the later ones are not", `1 <= i <= n + 1`, exclude each other, and each has probability at least `(1-e) p`. So `p <= 1/((1-e)(n+1))`. (This short argument is the reader's.)

*Forgetting.* Let `x` have the law `pi`, let `s` be the next letter and `x' = f_s x`. If we are told whether there was a jump, then `x` is one of at most `2|Y|/|A|` places: without a jump `x = s^(-1) x'`, and with a jump `s x` is one of the places that `g` sends to `x'`. So

    E = H(x | x', s) <= H_2(p) + p log(2|Y|/|A|).

*Following.* Let `x` in `D` be such that no word of at most `r` letters leads from `x` to a jump. Then `f_u x = u x` for these words, and `x` is fooled up to radius `r`, since `r <= m`. For all other `x` in `D` a random word of `r` letters meets a jump with probability at least `mu_0^r`. By stationarity the walker meets a jump within `r` moves with probability at most `r p`. So the weight of these other `x` is at most `r p / mu_0^r`, which tends to 0 as `n` grows.

*The limit.* So for large `n` the machine has level `r`, and

    F_r <= H_2(p) + p log(2|Y|/|A|) <= H_2(p) + (log 4 - log a_mu(n; m, e)) / ((1-e) n).

Here we used `p <= 1/((1-e)n)`; and `H_2(p)` is small for large `n`. Let `n` run through a sequence for which `-(1/n) log a_mu(n; m, e)` tends to its liminf. We get `(1-e) F_r <= liminf -(1/n) log a_mu(n; m, e) <= c_mu(e)`. This holds for each `r`. QED

## 2. The discovery rate: Theorem 2

*For all `m` and `e`:* `limsup over n of -(1/n) log a_mu(n; m, e) <= l c`, *where* `l = l(mu)` *and* `c = c(G,Sigma)`.

Let `b > 0`. By Kingman's theorem `|w_n|/n -> l` almost surely. So for large `n` we have `|w_i| <= (l + b) n` for all `i <= n` with probability at least `1 - e`. Let `R = ceil((l+b) n) + m + 1`, let `Y` be a world and `a` an `R`-right place. Let `w_1, w_2, ...` be a walk with this property, and for each `i <= n` let `v_i` be a shortest word in letters and inverse letters for `w_i`. Then the place of the traveller after `i` steps is `v_i a`. For `i = 0` this is clear. If it holds for `i`, the next place is `s v_i a`, and `s v_i` and `v_(i+1)` are words of length at most `R` for the same element, so `s v_i a = v_(i+1) a`. And `v_i a` is `m`-right: for words `u, v` of length at most `m` the words `u v_i` and `v v_i` have length at most `R`, so `u v_i a = v v_i a` exactly if `u = v` in `G`. So from `a` the traveller notices nothing with probability at least `1 - e`. So `a_mu(n; m, e) >= a(R)`, and `-(1/n) log a_mu(n; m, e) <= (R/n) (-(1/R) log a(R)) -> (l+b) c`. Let `b -> 0`.

With part 1, `(1-e) F <= c_mu(e) <= l c` for each `e > 0`. This proves Theorem 2. QED

## 3. A limit of machines

For each `k` let `(X_k, f_s, pi_k)` be a machine of level `k` with forgetting `E_k <= F_k + 1/k`. So `E_k -> F`.

**(3.1) Weights.** `pi(f_u x) >= mu_0^(|u|) pi(x)` for each machine, state and word. Indeed `pi = sum mu(s) f_s pi`, so `pi(f_s x) >= mu(s) (f_s pi)(f_s x) >= mu(s) pi(x)`.

If `x` is fooled up to radius `K + 1`, then `f_(s*) f_s x = x`, so also `pi(x) >= mu_0^K pi(f_s x)`. So for such `x` with `pi(x) > 0` the number

    q_k(s, x) = log( pi_k(x) / pi_k(f_s x) )       lies between  -K log(1/mu_0)  and  log(1/mu_0).

For all other `x` put `q_k(s,x) = 0`.

**(3.2) The mean of `q_k`.** `limsup of the mean of q_k(s,x) is at most F`, *where `x` has the law `pi_k` and `s` the law `mu`.*

*Proof.* `H(x | f_s x)` is the mean of `log( (f_s pi)(f_s x) / pi(x) )`. As `pi` is stationary, `log pi(x)` and `log pi(f_s x)` have the same mean, over `x` and `s`. So `E_k` is the mean of

    t_k(s,x) = log( (f_s pi_k)(f_s x) / pi_k(f_s x) ).

Since `(f_s pi)(f_s x) >= pi(x)`, we have `t_k >= q_k` for `x` fooled up to radius `K+1`. The other `x` have weight at most `1/k` for `k > K`. On them `t_k` may be negative, but not by much in the mean: let `T >= 1`, and let `d(y) = (f_s pi)(y)/pi(y)`. The mean of `-t_k` over all `x` with `t_k(s,x) < -T` is the sum over the `y` with `d(y) < e^(-T)` of `pi(y) d(y) log(1/d(y))`, so at most `T e^(-T)`. So the contribution of the other `x` to `E_k` is at least `-T/k - T e^(-T)`. So the mean of `q_k` is at most `E_k + T/k + T e^(-T)`. Let `k -> infinity`, then `T -> infinity`. QED

**(3.3) The limit.** Let `omega` be a nonprincipal ultrafilter on the natural numbers, `X` the ultraproduct of the sets `X_k`, with the Loeb probability `P` made from the `pi_k`. A subset of `X` is called internal if it is an ultraproduct of subsets `C_k` of `X_k`; its measure is the limit of `pi_k(C_k)` along `omega`, and each measurable set agrees with an internal one up to measure 0. The maps `f_s` act on `X`. They are measurable, and the image `f_s P` satisfies `mu(s) f_s P <= P`, since this holds for each `k`. So `f_u^(-1)` of a null set is a null set, for each word `u`. For each `r` the states fooled up to radius `r` form an internal set of measure 1. So almost every `x` in `X` is fooled up to every radius. Let

    q(s,x) = lim along omega of q_k(s, x_k),        x = (x_k).

This is a bounded measurable function, `P` is stationary, that is `P = sum mu(s) f_s P`, and by (3.2) the mean `F'` of `q` is at most `F`.

Let `x_0` have the law `P`, let `s_1, s_2, ...` be independent letters with the law `mu`, and `x_i = f_(s_i) x_(i-1)`. This is a stationary process. Let `S_i = q(s_1, x_0) + ... + q(s_i, x_(i-1))`. By Birkhoff's theorem `S_i / i` converges almost surely to a number `Q`, which depends on the path, and the mean of `Q` is `F'`. Let `v(x)` be the probability of `Q <= F'` if the walk starts at `x`. Since `Q` does not change if one leaves out the first step, `v(x_i)` is the conditional probability of `Q <= F'` given `x_0, s_1, ..., s_i`. By the martingale theorem `v(x_i)` tends almost surely to 1 if `Q <= F'`, and to 0 if not. But all `v(x_i)` have the same law. So `v` takes only the values 0 and 1, up to a null set. The mean of `v` is the probability of `Q <= F'`, which is not 0. So

> **(3.4)** there is a set `C` in `X` with `P(C) = 3b > 0`, such that for each `x` in `C` the walk that starts at `x` has `lim S_i / i <= F'` with probability 1.

**(3.5) The action.** Let `X_1` be the set of the `x` in `X` such that all `f_u x`, `u` a word, are fooled up to every radius. By (3.3) it has measure 1. For `g` in `G` and `x` in `X_1` let `g x = f_u x` for any word `u` with `[u] = g`. This does not depend on `u`. It is an action of `G` on `X_1`, since each `[s]` has the inverse `[s*]`, and it is free. The measure `P` is stationary.

*The density.* Let `C` be an internal set, made from sets `C_k` of states that are fooled up to radius `K+1` and have positive weight. On `C_k` the map `f_s` is one-to-one. So `pi_k(f_s C_k)` is the sum of `pi_k(x) e^(-q_k(s,x))` over `C_k`. The functions `q_k` are bounded. So `P(f_s C)` is the integral of `e^(-q(s,x))` over `C`. Images of null sets are null sets: on `X_1` the map `[s]` is the inverse of `[s*]`, so the image of a null set `N` in `X_1` is a part of the preimage of `N` under `f_(s*)`, and this is a null set by (3.3). Each measurable set agrees up to a null set with an internal set `C` as above. So the formula holds for all measurable sets. So the action preserves the measure class, and `dP([s]x)/dP(x) = e^(-q(s,x))`. Put `y = [s] x`. The density of `[s]P` with respect to `P` at `y` is `dP(x)/dP([s]x) = e^(q(s,x))`. So the relative entropy `KL([s]P || P)` is the mean of `q(s,x)` over `x`, and the Furstenberg entropy `sum mu(s) KL([s]P || P)` is `F'`. So `F' >= 0`.

## 4. A world made from a machine: c'_mu(e) <= F'

Fix `m`, `e` and `d > 0`. We show `a_mu(n; m, e) >= e^(-n(F' + 2d) - o(n))`.

**The good states.** For `x` in `C` almost surely `S_i <= n(F' + d)` for all `i <= n`, if `n` is large enough, depending on the walk. (Let `S_i <= i(F'+d)` for all `i >= i_0`. If `F' + d > 0`, this is enough for `i_0 <= i <= n`; and for `i < i_0` we have `S_i <= i_0 log(1/mu_0)`, which is below `n(F'+d)` for large `n`. We know `F' >= 0` from (3.5).) So there is `n_0` such that for each `n >= n_0` the set `C(n)` of the `x` in `C` for which

    Prob( S_i <= n(F' + d) for all i <= n )  >=  1 - e

has measure at least `2b`. Fix `n >= n_0`. Let `R = (K+1)n + 3Km + K + 1`. For each `k` let `A` be the set of the states `x` in `X_k` with `pi_k(x) > 0` that are fooled up to radius `R` and satisfy, for the walk `x_i` in the machine `X_k` that starts at `x`,

    Prob( pi_k(x_i) >= e^(-n(F' + 2d)) pi_k(x) for all i <= n )  >=  1 - e.

If `x` is fooled up to radius `R`, all `x_i` with `i < n` are fooled up to radius `K+1`, and `log(pi_k(x)/pi_k(x_i))` is the sum of the first `i` values of `q_k`. Only finitely many words have length at most `n`. So almost every point of `C(n)` is in the ultraproduct of the sets `A`. So there is a `k` with `pi_k(A) >= b`. Fix it, and write `X, pi` for `X_k, pi_k`.

**Sort by weight.** For a whole number `j >= 0` let `A_j` be the set of the `x` in `A` with `e^(-j-1) < pi(x) <= e^(-j)`, and let `Q_j` be the set of all states

    y = f_u x,     x in A_j,  u a word of at most n letters,  pi(y) >= e^(-n(F' + 2d)) pi(x).

So `A_j` is a part of `Q_j`, since `F' >= 0`. Each `y` in `Q_j` has weight more than `e^(-j-1-n(F'+2d))`. So

    |Q_j| <= e^(j+1+n(F'+2d)) pi(Q_j),        |A_j| >= e^j pi(A_j).

A state `y` is in `Q_j` for few `j` only: if `y = f_u x`, then by (3.1) `pi(y) >= mu_0^n pi(x)`, and as `x = f_(u') y` for a word `u'` of at most `Kn` letters (go back letter by letter with the words `s*`; `x` is fooled up to radius `(K+1)n`), `pi(x) >= mu_0^(Kn) pi(y)`. So `log(1/pi(x))` lies in an interval that depends only on `y` and has length `(K+1) n log(1/mu_0)`. So `y` is in at most `L_n = (K+1) n log(1/mu_0) + 2` of the sets `Q_j`. So

    sum_j pi(Q_j) <= L_n,         sum_j pi(A_j) = pi(A) >= b.

So for some `j` the set `A_j` is not empty and `pi(A_j) >= (b/L_n) pi(Q_j)`. Fix this `j`. Then

    (4.1)   |A_j| / |Q_j|  >=  (b/L_n) e^(-1-n(F'+2d)).

**The world.** Let `Y` be the set of all `f_u y` with `y` in `Q_j` and `u` a word of at most `Km` letters. So `|Y| <= N |Q_j|`, where `N` is the number of these words; it does not depend on `n`. Each `z` in `Y` is `f_(u) x` for some `x` in `A` and a word `u` of at most `n + Km` letters. So `z` is fooled up to radius `R - n - Km >= 2Km + K + 1`. For each letter `s` consider the map `z -> f_s z` on those `z` in `Y` for which `f_s z` is in `Y` too. It is one-to-one, because `f_(s*) f_s z = z`. So it can be completed to a permutation of the finite set `Y`. Now `Y` is a world.

*Every `y` in `Q_j` is `m`-right in `Y`.* Let `u` be a word of at most `m` letters and inverse letters. Replace each `s^(-1)` in it by `s*`. We get a word `u~` of at most `Km` letters. Then `u y`, computed in the world, is `f_(u~) y`. This is shown letter by letter. Let `z = f_(v~) y` be the place that is reached before the next letter. For a letter `s` the state `f_s z` is in `Y`, so `s z = f_s z`. For a letter `s^(-1)` let `z' = f_(s*) z`. It is in `Y`, and `f_s z' = z`, since `z` is fooled up to radius `K+1`. So `s z' = z` in the world, and `s^(-1) z = z'`. Now let `u, v` be two such words. `f_(u~) y = f_(v~) y` exactly if `[u~] = [v~]`, since `y` is fooled up to radius `Km`. And this says `u = v` in `G`.

*The traveller.* Let `x` be in `A_j`. With probability at least `1 - e` all states `x_i`, `i <= n`, of the walk in the machine are in `Q_j`. Then the traveller in the world `Y` who starts at `x` and gets the same letters goes through the same places, and they are all `m`-right. So by (4.1)

    a_mu(n; m, e)  >=  |A_j| / |Y|  >=  (b/(N L_n)) e^(-1-n(F'+2d)).

Here `b` and `N` do not depend on `n`, and `L_n` grows linearly. So `limsup -(1/n) log a_mu(n; m, e) <= F' + 2d`. This holds for all `d > 0` and all `m`. So

    (4.2)   c'_mu(e) <= F' <= F.

With part 1 this proves Theorem 1. QED

## 5. The limit action: Theorem 3

The action of (3.5) is free, preserves the measure class, and has the stationary measure `P` with Furstenberg entropy `F'`. By part 1 and (4.2), `(1-e) F <= c_mu(e) <= F' <= F` for all `e > 0`. So `F' = F`. QED
