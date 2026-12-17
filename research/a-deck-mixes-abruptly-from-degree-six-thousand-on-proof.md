---
rg: 2
id: a-deck-mixes-abruptly-from-degree-six-thousand-on-proof
kind: route
title: "Given the paths of the earlier cards, the entropy of a card grows at rate at least about u log(ud), because on every link between two free places it grows by a convex function with a supporting line"
target: a-full-deck-mixes-abruptly-from-degree-six-thousand-on
requires: [a-deck-with-a-fixed-share-of-blanks-has-cutoff, a-full-deck-mixes-abruptly-when-one-card-relaxes-at-once, a-deck-with-blanks-on-random-regular-graphs-has-cutoff]
---

**Setting.** `c = 2 sqrt(d-1)/d`. All eigenvalues of `P` except one eigenvalue 1 are at most `c + o(1)` in absolute value. `λ_2 = 1 - c` is the gap of one card up to `o(1)`, and `t_rel = 1/λ_2`. The terms `o(1)` are left out below; all inequalities that matter are strict. `L` is the generator of the deck. *Layer `k`* consists of the shapes with `k` boxes below the first row, and `y = k/N`.

We quote two proofs:

* **[D]**, `a-deck-with-a-fixed-share-of-blanks-cutoff-proof`: its sections 1 to 4, 6 and 7. Its section 5 is replaced by sections 1 and 2 here. Its sections 6 and 7 use `a-deck-with-blanks-on-random-regular-graphs-has-cutoff`, for the energy of the layers with few cards and for the lower half.
* **[G]**, `a-deck-mixes-abruptly-when-one-card-relaxes-at-once-proof`: the notation of section 1 and the bound (B).

`ε > 0` is small, and it may change from line to line by a constant factor.

## 1. How fast a card spreads among moving blockers

Take the infinite `d`-regular tree and one card. Each other place is *blocked* with probability `1-u`, independently, and *free* otherwise. The rings move the blockers. Let `env` be the paths of the blockers, `K_t` the law of the place `Z_t` of the card given `env`, and `H_t` the mean of `-sum_x K_t(x) log K_t(x)`.

**Lemma 1.** For `ud > 1` we have `H_t >= t g(u)` with `g(u) = (u - 2/d) log(ud) - 1/d`.

*Proof.* A ring between the card and a blocker is seen in `env`. It moves the values of `K` and does not change them. A ring between two free places is not seen. So on such a link the values `a, b` of `K` at the two ends flow together at rate `1/d`, and `H_t` grows at the rate

    (1/d) · mean of  sum (a-b) log(a/b)  over the links between two free places.

The function `(a-b) log(a/b)` is convex and homogeneous of degree 1. Let `0 < t < 1` and `ℓ = log(1/t)`. The supporting line at `b/a = t` gives for all `a, b >= 0`

    (a-b) log(a/b)  >=  a(ℓ + 1 - t) - b(ℓ - 1 + 1/t).

Direct the tree so that each place has exactly one parent. Let `a` be the value at the parent and `b` the value at the child. Let `n(x)` be the number of free neighbours of `x`, and `n'(x) = 1` if the parent of `x` is free, otherwise 0. Then the rate is at least

    (1/d) E[ (n - n')(Z_t)(ℓ + 1 - t) - n'(Z_t)(ℓ - 1 + 1/t) ]  =  (1/d) E[ n(Z_t)(ℓ + 1 - t) - n'(Z_t)(2ℓ + 1/t - t) ].

Seen from the card, the blockers are stationary, so `E n(Z_t) = ud`. And `n' <= 1`. For `t = 1/(ud)` the rate is at least

    (1/d)( ud(log(ud) + 1) - 1 - 2 log(ud) - ud + 1/(ud) )  >=  g(u). ∎

## 2. Typical paths

Let `K_{j,b}(x,y)` be the chance, given `env`, to be at `y` at time `b` from `x` at time `j`. The numbers `-log K_{0,t}(Z_0,Z_t)`, `t = 1, 2, ...`, are `>= 0` and subadditive along the stationary process seen from the card.

*This process is ergodic.* A function on which its form vanishes is unchanged by all exchanges of blockers inside each of the `d` branches at the card. By the theorem of Hewitt and Savage, applied to each branch, it is constant.

By Kingman's theorem `-(1/t) log K_{0,t}(Z_0,Z_t)` tends almost surely to `h(u) = lim H_t/t`, and `h(u) >= g(u)` for `ud > 1`. The process is reversible. So the same holds for `K_{j,b}(Z_j,Z_b)` when `b` is fixed and `b-j` grows. Hence for every `ε > 0`

    p_b(u) = P( K_{j,b}(Z_j,Z_b) > exp(-(h(u)-ε)(b-j) + εb) for some whole 0 <= j < b )  ->  0      (b -> infinity),

since for small `b-j` the right side is above 1. Kernels of paths that stay in a ball are smaller, so `p_b(u)` is a bound for them too.

*One `b` for almost all `u`.* By Egorov's theorem `p_b -> 0` uniformly on a set `G` of values `u` whose complement has measure at most `ε`. Put

    ρ(u) = min(2λ_2, max(g(u), 0))  for ud > 1,       ρ(u) = 0  for ud <= 1.

So `ρ <= h` everywhere. In [D], section 4, the cards of a set `S` are divided into `m` classes of consecutive cards. To each class belongs an interval of values `u`, the share of places free of earlier cards, of length at most `1/m`.

* *The interval meets `G` in a point `u'`.* Compare the class with blockers of density `1-u'`. They differ from the true ones by a share of at most `1/m` of the places, so for large `m` seldom inside a given ball. The class gets the rate `ρ = max(ρ(u') - 2ε, 0)`.
* *The interval does not meet `G`.* These classes have at most `εN` cards together. They get the rate `ρ = 0`; no path of theirs is called untypical. They are left out of the linear sum in [D], section 3, and we only use that their `W_i <= 1` never increases.

The constants are chosen in the order `ε`, `G`, `b`, and then as in [D].

## 3. The first half of the time

Let `s = (1+δ) t_rel (log N)/2`. In [D], sections 1 to 3, put the rate `ρ` of the class in place of `2λ_2` in the definition of "untypical". The lemma on one window holds with `A = C b e^{4εb} e^{-ρb}`, because `ρ <= 2λ_2` gives

    sum_j e^{-(ρ-ε)(b-j-1)} e^{-2λ_2(j+1)}  <=  b e^{εb} e^{-ρb}.

The number `κ` there is chosen for the smallest `A`, and the bound `D` of the local terms is taken with the smallest `A` too. A card whose `W_i` stays above `C/N` loses at least `(ρ-5ε)b` in `log W_i` per ordinary window. As `2λ_2 s = (1+δ) log N`, the bound (3) of [D] becomes: for all sets `S` of `k = yN` cards at once, outside an event of probability `N^{-cN}` with some `c > 0` that depends on `ε`,

    prod_{i in S} W_i  <=  N^{-k + θ(y)N + εN},        θ(y) = integral over [1-y,1] of (1 - ρ(u)/(2λ_2)) du.

So the part `g_s` of the density of the deck at time `s` that lives on the good event satisfies `|(g_s)_S|_2² <= N^{θ(y)N + εN}` for every `S`, where `(g_s)_S` is its projection to the places of the cards of `S`.

## 4. Two energy bounds

**Lemma 2.** On layer `k`

    L >= (y - β)N/2,      β = min over K > 0 of  4K/27 + (2c)^{1/2} ( (1+1/K)^{1/2} + (1/K)^{1/2} ),   plus  2/sqrt(d).

*Proof.* Notation of [G], section 1, with `Q = J` and `E = P - J`, so `|E| <= c`. In particular `A` is a random half of the places, `v_x = sqrt(ρ_x)`, `S_x = 2 sum_{z in A} E(x,z)T_z`, `w = (1/N) sum_{y not in A} v_y` and `n = N - |A|`. (Here `ρ_x` is the state of `ψ` on `x` and `A`; it has nothing to do with the rate `ρ(u)` of section 2.) But now take

    h(t) = min(1, (t/K)^{1/2}) for t >= 0,     h(t) = 0 for t < 0,     h_x = h(S_x),     u_x = h_x v_x h_x.

We need an upper bound of `<ψ,H_E ψ> = 4 𝔼 sum_{x not in A} <ψ,S'_x ψ>` only, where `S'_x` is the sum of `E(x,y)τ_xy` over `y != x` not in `A`.

*First part.* As in [G], `S'_x ψ = S_x ψ/2 + sum_{y != x} ±E(x,y) τ_xy ψ` with independent fair signs. The mean norm of the last sum is at most `( sum_{y != x} E(x,y)² )^{1/2} <= 1/sqrt(d)`. And `t(1-h(t)) <= 4K/27` for every real `t`: the maximum is at `t = 4K/9`, and for `t < 0` the left side is negative. So for given `x` outside `A` the mean of `<(1-h_x)ψ,S'_x ψ>` is at most `2K/27 + 1/sqrt(d)`. Sum over `x` and multiply by 4: at most `N(4K/27 + 2/sqrt(d))`.

*Second part.* As in [G], `|<h_x ψ,τ_xy ψ>| <= <u_x,v_y>^{1/2}`, and `<u_x,v_y> >= 0`. Since `|E| <= P + J` entry by entry, it is enough to bound the sums with `P` and with `J`. First

    sum_{x,y not in A} J(x,y)<u_x,v_y> = sum_x <u_x,w> <= sum_x |h_x w h_x|_2 <= sum_x |h_x² w|_2 <= (1/K) sum_x |S_x w|_2 <= cn/K.

Here `|h_x w h_x|_2² = tr(h_x² w h_x² w) <= |h_x² w|_2²` by the Cauchy-Schwarz inequality, then `h(t)² <= |t|/K`, and the last step is (1) of [G] with `|w|_2 <= n/N` and `2 sqrt(n|A|) <= N`. Next, `|u_x|_2 <= 1` and `|v_y|_2 = 1`, so

    sum_{x,y not in A} P(x,y)<u_x,v_y>  <=  cn/K + sum E(x,y)<u_x,v_y>  <=  cn/K + cn.

The mean of `n` is `N/2`, and the means of the sums of `P(x,y)` and of `J(x,y)` over `x != y` not in `A` are at most `N/4`. By the Cauchy-Schwarz inequality the second part is at most

    4 (N/4)^{1/2} ( (cN/2)(1+1/K) )^{1/2} + 4 (N/4)^{1/2} ( cN/(2K) )^{1/2}  =  N (2c)^{1/2} ( (1+1/K)^{1/2} + (1/K)^{1/2} ).

*Sum.* `H_J <= λ_1 - 1 = N - k - 1` on layer `k`, and the trace of `P` is 0. So `L = (N - H_J - H_E)/2 >= (k - βN)/2`. ∎

The sign of the eigenvalues of `P` plays no role, only `|E| <= c`.

**Lemma 3** (G. Alon; (B) in [G]). On layer `k` we have `L >= k(1 - y - 2c)`.

## 5. The condition

In the second half of the time, again of length `s`, the square of the norm of the part in layer `k` falls by the factor `N^{-(1+δ) t_rel L_k}`, where `L_k` is a lower bound of `L` on the layer. By [D], section 6, with the bounds of section 4 here in place of `kλ_2/20`, the layers `k > ρ_0 N` disappear if

    θ(y) N  <  t_rel L_k - (a fixed positive multiple of N)      for all y >= ρ_0.

Let `u_c` be the point where `g(u_c) = 2λ_2`. For `y <= 1-u_c` we have `θ(y) = 0`, and by Lemma 3 it is enough that `u_c > 2c`. For `y = 1-v` with `0 <= v <= u_c` it is enough, by Lemma 2 and after multiplication with `2λ_2`, that

    M(v) = (1 - v - β) - integral over [v,u_c] of (2λ_2 - ρ(u)) du  >  0.

`ρ` grows on `[0,u_c]`, so `M'(v) = 2λ_2 - 1 - ρ(v)` falls, and `M` is concave. So the two ends `v = 0` and `v = u_c` are enough. The integrals of `ρ` and of `g` over `[0,u_c]` differ by less than `10/d²`.

**`d = 6000`.**

| quantity | value |
|---|---|
| `c` | 0.025818 |
| `2λ_2` | 1.948365 |
| `β`, with `K = 1.2` | 0.71871 |
| `u_c` | 0.26471 |
| integral of `g` over `[0,u_c]` | 0.24010 |
| `M(0) = 0.28129 - (0.51575 - 0.24010)` | 0.0056 |
| `M(u_c) = 0.73529 - 0.71871` | 0.0166 |

And `u_c > 2c = 0.0516`.

**`d > 6000`.** Write `D` for `d` times the derivative in `d`. `β` falls. `D(2λ_2) <= c`, and `D g(u) = u - 1/d + (2/d) log(ud) >= u - 1/d` for `ud >= 1`. So `u_c` falls as long as `u_c > c + 1/d`, and the integral in `M(0)` changes at a rate of at most

    c u_c - u_c²/2 + u_c/d + 2/d²  =  -(u_c/2)(u_c - 2c - 2/d) + 2/d².

The term `2/d²` comes from the values `u` below about `2.9/d`, where `ρ = 0`. The rate is negative for every `d >= 6000`: `g(2c + 2/d)` is at most about `(4/sqrt(d)) log(4 sqrt(d))`, which is 0.30 at `d = 6000` and falls, while `g(u_c) = 2λ_2 > 1.9`. As `g' <= 1 + log d`, we get `u_c - 2c - 2/d >= 1.6/(1 + log d)`, and `c · 1.6/(1 + log d)` is far above `2/d²`. At `d = 6000` the rate is about `-0.028`. So `M(0)` and `M(u_c) = 1 - u_c - β` grow with `d`, and the condition holds for every `d >= 6000`. At `d = 5500` these bounds are not enough.

## 6. End of the proof

*Upper half.* The layers `k > ρ_0 N` disappear by section 5. For the layers `1 <= k <= ρ_0 N` and for the rare event the argument is that of [D], section 6, word for word. So the total variation distance at time `2s = (1+δ) t_rel log N` tends to 0, from every start.

*Lower half.* As in [D], section 7: make all but a small fixed share of the cards blank. This does not increase the distance from uniform, and for the deck with blanks the distance at time `(1-δ) t_rel log N` tends to 1 from almost all starts. For the full deck the distance is the same from every start, since one may rename the cards. ∎
