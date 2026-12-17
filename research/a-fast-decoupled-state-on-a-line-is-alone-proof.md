---
rg: 2
id: a-fast-decoupled-state-on-a-line-is-alone-proof
kind: route
title: One step costs little entropy, so most blocks look right given their surroundings; and surroundings hardly help
target: a-fast-decoupled-state-on-a-line-is-alone
requires: []
---

Notation as in the claim; `q = log(1/p)`. Distances and the range are meant in the maximum norm. All `D` are relative entropies with respect to `mu`, for two successive times with respect to the stationary pair. We may take `w(n) >= 2r`.

## Three facts
Let `lambda` be the law at one time, `lambda'` the law one step later, `X` the letters at the first time, `Y` those at the second. The `Y`-window is a cube, the `X`-window the same cube enlarged by `r` on all sides, so it contains all parents of the `Y`-window.

**Fact 1.** `R := mean under lambda of D( lambda(X|Y) | mu(X|Y) ) = D(lambda on the X-window) - D(lambda' on the Y-window)`.
*Proof.* Given `X`, the law of `Y` is the same for both. Compute `D` of the pair `(X,Y)` in two ways. []

**Fact 2.** Cut the `X`-window into blocks of side `n + 4r`, in a fixed order (on the line from left to right); leave out what remains at the edge. In a block let `I` be the cube of side `n` in the middle and `I'` the rest. Let `Z` consist of `X` on all earlier blocks, `X` on `I'`, and all `Y` in the window at distance `> r` from `I`. Let `e` be the share of the block in `R` by the chain rule. The shares add up to at most `R`, and

`mean under lambda of sum_a |lambda(X_I = a | Z) - mu(X_I = a | Z)| <= delta(n,e) := 4 p^(-(n+2r)^d) (e/2)^(1/2)`.

*Proof.* By the chain rule `e` is at least the mean of `D(X_I | Y, X on earlier blocks, X on I')`. Let `Y*` be the letters `Y` within `r` of `I`. Given `(Z, Y*)`, the mean of the sum of differences is at most `2 (e/2)^(1/2)` by Pinsker's inequality. The parents of `Y*` lie in `I` and `I'`. So given `Z` and `X_I = a`, the letters `Y*` have a probability `w*(a)` that is the same product of transition probabilities for `lambda` and `mu`, and `p^((n+2r)^d) <= w* <= 1`. By Bayes the laws of `X_I` given `Z` are those given `(Z, Y*)`, divided by `w*` and normed. The norming sums are at least 1, so the sum of differences grows by at most the factor `2 p^(-(n+2r)^d)`. []

**Fact 3.** Under (D+), for every value of `Z` and every pattern `a` on `I`: `mu(X_I = a | Z) <= exp(k(n)) mu(a)`, where `k(n) = c(n) + q m(n)` and `m(n)` is the number of letters of `Z` that are near: `X` at distance `<= w(n)` from `I`, `Y` at distance `<= w(n) + r`. On the line `m(n) <= 3w(n) + 2r`. In `Z^d`, `m(n) = o(n^d)` if `w(n) = o(n)`.
*Proof.* Let `Z_far` be the other letters of `Z`. The parents of its `Y`-letters are at distance `> w(n)` from `I`, so given all `X` at distance `> w(n)` they are independent of `X_I`. Averaging (D+) gives `mu(X_I = a | Z_far) <= exp(c(n)) mu(a)`. Given `Z_far`, the near letters take any prescribed values with probability at least `p^(m(n))`: fix also the time before and all `X` at distance `> w(n)`; then the near `X` are independent with probabilities `>= p`, and after them the near `Y`. Divide. On the line there are at most `w(n)` near letters `X` on the left, `2r` on the right (only `I'`), and `w(n)` near letters `Y` on each side. []

## Part 1
Let `nu` be translation invariant and stationary and `D_W` its relative entropy on a cube of side `W`. Since `mu(x) >= p^(W^d)` for every pattern, `D_W <= q W^d`. So with a suitable constant `C1` there are arbitrarily large `W` with `D_(W+2r) - D_W <= C1 W^(d-1)`: otherwise adding up over multiples of `2r` contradicts the bound. Fix `n`. For such `W` there are at least `C2 W^d` blocks, where `C2 > 0` depends on `n`, so one of them has a share `e <= (C1/C2)/W`. The means of `nu(X_I = a | Z)` and `mu(X_I = a | Z)` under `nu` and Facts 2 and 3 give

`nu(a) <= exp(k(n)) mu(a) + delta(n,e)`,

and `W -> infinity` gives `nu(a) <= exp(k(n)) mu(a)` for every pattern `a` on a cube of side `n`. With (D+) as in part 1, `k(n) = o(n^d)`. []

## Part 2
Now `d = 1`. Let `A` be an event on an interval `J`, `T` a time, `n = |J| + 2rT`, and `f(x)` the probability of `A` at time `T` given the pattern `x` on the `n` places that matter. As `mu` is fast, the mean of `|f - mu(A)|` under `mu` is at most `2 C n^C exp(-gT)` (apply the definition to the event `f > mu(A)`). By part 1

`|nu(A) - mu(A)| <= mean of |f - mu(A)| under nu <= 2 C n^C exp(k(n) - gT)`.

Here `gT = g (n - |J|)/(2r)`, and `limsup k(n)/n = limsup (c(n) + 3w(n)q)/n < g/(2r)`. So the right side tends to 0. []

*Where the line enters.* In `Z^d` the letters near a cube of side `n` number at least about `n^(d-1)`, and `gT` is of order `n`. For `d >= 2` the loss is not smaller than the gain.

## Part 3
Let `J` lie in `[-j,j)`. Let `t` be large, `S = floor(t/2) >= 2j`, and `lambda_s` the law at time `s` for some start.

**A good time.** For `s = t-2S, ..., t-S-1` take windows whose half-width shrinks by `r` in each step, from `j + 3rS` to `j + 2rS`. The `Y`-window of one step is the `X`-window of the next, so by Fact 1 the costs `R` of these `S` steps add up to at most `2(j+3rS)q`. So there is an `s` with `S < t-s <= 2S` and `R <= 7rq`.

**The entropy at this time.** Let `N` be the interval of half-width `j + r(t-s)`; it lies in the `X`-window. Fix `l`, choose `e > 0` with `p^(-l) delta(l,e) <= 1`, and use Fact 2 with `n = l`. At most `7rq/e` blocks have a share above `e`; call them bad. Write `D(lambda_s on N)` as the sum, from left to right over pieces of `N`, of the means of `log( lambda_s(piece | N left of it) / mu(piece | N left of it) )`.
- A single letter costs at most `q`. Use this for the places in `I'`, for bad blocks, and for the at most `2(l+4r)` places at the ends of `N`.
- Let `I` belong to a good block. The letters of `N` left of `I` are part of `Z`. Averaging Facts 2 and 3 over the rest of `Z` gives `lambda_s(X_I = a | N left of I) <= exp(k(l)) mu(a) + eps(a)`, where the mean of `sum_a eps(a)` is at most `delta(l,e)`. Since `mu(a) >= p^l` and `k(l) >= 0`, the mean of `log( lambda_s(X_I | N left of I) / mu(X_I) )` is at most `k(l) + p^(-l) delta(l,e) <= k(l) + 1`.
- For the same `I`, `mu(X_I = a | N left of I) >= p^(w(l)) exp(-b(l)) mu(a)`: given `X_I` and the letters further left than `w(l)`, the letters between take any values with probability at least `p^(w(l))` (fix the time before); then use (D-).

Together `D(lambda_s on N) <= |N| K(l) + C(l)` with `K(l) = ( k(l) + 1 + b(l) + w(l)q + 4rq )/l`, and `C(l)` depends on `l` only, not on `t` or the start. By assumption `limsup K(l) = limsup ( c(l) + b(l) + 4w(l)q )/l < g/(2r)`. Fix `l` with `K(l) < g/(2r)` and set `theta = 2r K(l)/g < 1`.

**A first bound.** For an event `A` on `J` let `f_A(x)` be the probability of `A` at time `t` given `x` on `N` at time `s`. Let `h > 0` and let `H` be the set of `x` with `|f_A(x) - mu(A)| > h` for some `A` on `J`. As `mu` is fast, `mu(H) <= C(J,h) |N|^C exp(-g(t-s))`. Data processing gives `lambda_s(H) log(1/mu(H)) <= D(lambda_s on N) + log 2`. Since `|N| = 2j + 2r(t-s)`, we get `lambda_s(H) <= theta + o(1)`. So the total variation distance between `lambda_t` and `mu` on `J` is at most `h + theta + o(1)`, uniformly over all starts, and `h` was arbitrary. (If `c`, `b`, `w` are all `o(n)`, then `K(l) -> 0`, so `theta` can be taken as small as we like, and the proof ends here.)

**From `theta` to 0.** (This step proves "zero or one": it uses only that the mean of `|f_A - mu(A)|` under `mu` tends to 0 and that one step is continuous on local laws.) Let `b_J(t)` be the supremum over all starts of this distance at time `t`. It does not increase with `t`, since a run from time 1 on is a run. Let `b_J` be its limit and `B = sup_J b_J <= theta < 1`. By compactness there is a run `(lambda_s)`, `s <= 0`, without a beginning, whose distance from `mu` on `J` at time 0 is `b_J`: take starts that nearly reach `b_J(t)`, count time from `t`, and pass to a limit. At each time `s <= 0` the limit has distance at most `b_J'` from `mu` on every interval `J'`, so at most `B` on all of `Z`. Hence `lambda_s = (1-B) alpha + B gamma` with probability measures `alpha`, `gamma` and `(1-B) alpha <= mu`. Run from `s` to 0. Under `alpha` the mean of `|f_A - mu(A)|` is at most `1/(1-B)` times that under `mu`, which tends to 0 as `s -> -infinity`. The part `gamma` is again a start, so at time 0 its distance on `J` is at most `b_J + o(1)`. Hence `b_J <= B b_J`, and `b_J = 0`. []

## The corollaries
1. If the first one fails, the bound of (D+) holds for all large `n` and all words with `w(n) = dn` and `c(n) = c'n`; adding up over words, it holds for all events `A` on the interval. Then `limsup (c(n) + 3w(n)q)/n = c' + 3dq < g/(2r)`, and part 2 says that `mu` is the only one.
2. In the same way from part 3, with `c' + b' + 4dq < g/(2r)`. []
