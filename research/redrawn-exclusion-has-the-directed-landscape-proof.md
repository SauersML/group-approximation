---
rg: 2
id: redrawn-exclusion-has-the-directed-landscape-proof
kind: route
title: "Proof: the shape of a corner returns exactly, this gives control between and beyond the points, and then the landscape is the only possible limit"
target: redrawn-exclusion-has-the-directed-landscape
requires: [reversible-moves-keep-the-limit-from-every-start]
---

*17 December 2026, one AI agent, by hand. Readers: see the review pages that name the hash of this file.*

**What I am least sure of.** The use of Theorem 5.2 of (DZ) with functions `B_(s,n)` that are not random (Section 4). I went through its printed proof for this case and saw no obstacle. Then the passage of the order to the limit, also in Section 4.

**Quoted, not proved here.**
(E) `reversible-moves-keep-the-limit-from-every-start` and its proof page; "E, Section 6" and so on refer to the proof page.
(DZ) D. Dauvergne, L. Zhang, arXiv:2412.13032v3, Theorem 5.2, with Remarks 1.2(1) and 1.4(1): the rational times may be replaced by any countable dense set of times in an open interval. (The remarks speak of their Theorems 1.1 and 1.3; the proof of Theorem 5.2 uses the times only through Theorem 1.3.)
(DL) Dauvergne, Ortmann, Virág, arXiv:1812.00309: `𝓛` is continuous, and for `s < t` and compact `K` there is a random finite `C` with `𝓛(Y,s;X,t) <= -(X-Y)^2/(2(t-s)) + C` for all real `Y` and `X` in `K`, and `𝓛(X,s;X,t) >= -C (1+|X|)^(1/2)` for all real `X`.

As in (E), `P = P_(a|b)` is the corner start with `h(0) = 0`, `a = a'T^(-1/3)`, `b = b'T^(-1/3)`, `a' ≠ b'`, `θ = a - b`, `λ = (tanh a - tanh b)/2`, and `|λ - θ/2| <= C/T`.

## 1. The shape of a corner returns

**Lemma 1.** *Let `Φ >= 0` be bounded, depend on finitely many heights, and satisfy `Φ(h+2) = Φ(h)`. Then for the rule on `Z`, for all `t >= 0`,*

    E_P [ Φ(h_t) e^(θ h_t(0)) ] = e^(λt) E_P [ Φ(h_0) ].

*Proof.* On the interval `I` of (E) we have `νP_t = e^(λt) ν`. Integrate `Φ(h) 1(h(0) = 0)` against both sides. The right side is `e^(λt) E_P Φ`. The left side is the sum over even `u` of `e^(-θu) E_P[ Φ(h_t) 1(h_t(0) = -u) ] = E_P[ Φ(h_t) e^(θh_t(0)) ]`. Now let `N -> infinity`. The heights near 0 converge in law, and `e^(θh_t(0))` is uniformly integrable, since the number of changes at one place up to time `t` has exponential moments of every order, bounded independently of `N` (E, Section 2). ∎

By monotone limits the identity holds for the indicator of an event `Ω` that is an increasing union of events as in the lemma. So for `t <= CT` and every `κ > 0`

    P( h_t ∈ Ω ) <= (C/κ) P( h_0 ∈ Ω ) + P( e^(θ(h_t(0) - t/2)) < κ ).      (1.1)

By Proposition 6 of (E), `(h_(tT)(0) - tT/2) T^(-1/3)` converges in law. So the last term, at time `tT`, is as small as we like for small `κ`, uniformly for large `T`.

## 2. Corners, between the points and far away

**Lemma 2.** *Let the start be `P_(a|b)` and `t > 0`.*
*(i) For all `M, ε > 0` the probability that `|𝔥_T(X;0,t) - 𝔥_T(X';0,t)| > ε` for some `X, X'` in `[-M,M]` with `|X-X'| <= η` tends to 0 if first `T -> infinity`, then `η -> 0`.*
*(ii) Let the rescaled mean slopes of the start be `-Q` on the left and `Q` on the right, `Q > 0`, and let `q > Q`. The probability that `𝔥_T(X;0,t) >= q|X|` for some `|X| >= M` tends to 0 if first `T -> infinity`, then `M -> infinity`.*

*Proof.* (i) The event does not change if a constant is added to the height, and it depends on finitely many heights. For the start itself, a random walk with small drift on each side, the statement is Donsker's theorem. Use (1.1): first choose `κ`, then `η`.
(ii) Let `q' = (q+Q)/2` and `Ω_M = { 𝔥(X) - 𝔥(0) >= q'|X| for some |X| >= M }`. For the start, Kolmogorov's inequality on `2^j <= |X| <= 2^(j+1)` bounds the probability by a constant times `2^(-j)`, uniformly for large `T`; the sum over `2^(j+1) >= M` tends to 0. By (1.1) the same holds at time `t`. If the event of (ii) happens and `Ω_M` does not, then `𝔥_T(0;0,t) >= (q-q')M`, and `𝔥_T(0;0,t)` is tight. ∎

So for corner starts the convergence in Proposition 6 of (E), jointly with the start and for finitely many times, is uniform on compact sets in `X`.

## 3. Fixed starts

Let starts at time 0 be given with `|𝔥_T(X;0,0)| <= A(1+|X|)`, converging uniformly on compact sets to a continuous `𝔥_0`. Put `𝔥(X,t;𝔥_0) = inf over Y of ( 𝔥_0(Y) - 𝓛(Y,0;X,t) )`.

**Lemma 3.** *For finitely many times `t_j > 0`, `𝔥_T(·;0,t_j)` converges jointly in law to `𝔥(·,t_j;𝔥_0)`, uniformly on compact sets.*

*Proof.* At finitely many points this is the theorem of (E). It remains to control the oscillation. Let `J_1, ..., J_n` be compact intervals, and let `Φ` be the vector of all numbers `sup over J_l` and `inf over J_l` of the height at the times `t_j`. All its entries are continuous for uniform convergence on compact sets, and increasing in the height.
In Section 6 of (E) the given start lies, on an event `𝓔` for a corner start `V_T`, below `V_T` everywhere, and for a second corner above it. The rings are independent of `V_T`. So for bounded continuous increasing `f`

    E f( Φ(given start) ) <= E[ f( Φ(V_T) ) | 𝓔 ],

and in the other direction for the second corner. By Lemma 2 and Proposition 6 of (E) the right side converges to `E[ f(Φ(𝔥(·;V))) | 𝓔 ]`. The bounds (6.1) and (6.2) there hold for all `X` at once, and the second term in (6.2) tends to infinity uniformly for `X` in a compact set, by (DL). As in the conclusion of that section, let `B -> infinity` and `d -> 0`: `E f(Φ(given start))` converges to `E f(Φ(𝔥(·;𝔥_0)))`. Increasing `f` determine the law of a vector. So `Φ` converges in law.
Now cut `[-M,M]` into intervals `J_l` of length at most `η`. The largest difference `sup - inf` over the `J_l` converges in law to that of `𝔥(·,t_j;𝔥_0)`, which is continuous. So it is small for small `η`. This is tightness for uniform convergence. ∎

**Lemma 4.** *Let also `𝔥_T(X;0,0) <= C_0 + q'|X|` for all `X`, and `q > q'`, `q > 0`, `t > 0`. The probability that `𝔥_T(X;0,t) >= q|X|` for some `|X| >= M` tends to 0 if first `T -> infinity`, then `M -> infinity`.*

*Proof.* We may take `q' > 0`. Let `q' < Q < q`, and let `V_T` be the corner start with slopes `-Q`, `Q`, raised by an even whole number so that its rescaled height at 0 is about `C_0 + 1`. The event `V_T >= C_0 + q'|X| for all X` has a probability at least `p > 0` for all large `T`: the start converges in the norm `sup |f(X)|/(1+|X|)`, and the limit stays above this line with positive probability, as in Section 6 of (E). On it the given start stays below the one from `V_T`. The given start is fixed and the rings do not depend on `V_T`, so the condition does not change the law of its later heights. So the probability in question is at most `1/p` times the one for `V_T`, which tends to 0 by Lemma 2 (the added constant is harmless, as `q` may be lowered a little). ∎

## 4. All starts at once: the hypotheses of (DZ)

Now change the sign, to agree with (DZ): `f` stands for minus a rescaled height. For a function `f` with a Lipschitz constant and large `T` let `[f]` be the largest height function `h` whose rescaled height is at most `-f` at the lattice points. The rescaled `-f` has slopes at most 1 on the lattice for large `T`, so the largest whole numbers of the right parity below it form such a height function, and the error is at most `2 (T/2)^(-1/3)`.

Let the starts of the theorem be given, with their constant `A`. Let `𝒫` be a countable dense set of times in `(-1, infinity)` that contains all `s_i` and `t_(ij)`. The rings are given for all times, so we may start at any time in `𝒫`. Put

    B_s(X) = -(A + 2 + s)|X|,     s in 𝒫,

let `H` be the countable set of continuous piecewise linear functions with rational break points and values that are constant outside a compact interval, and `H_s = H + B_s`. For `s < t` in `𝒫` and `f` in `H_s` let `K^T_(s,t) f = -𝔥_T(·; s, t)` for the start `[f]` at time `sT`. Let `K^T_i(t)` be the same for the `i`-th given start and times `t > s_i` in `𝒫`.

By Lemma 3 each of these countably many random functions is tight for uniform convergence on compact sets. So along a subsequence they converge jointly in law; call the limits `K_(s,t) f` and `K_i(t)`, and put `K_(s,s) f = f`. By Skorokhod's theorem let the convergence be almost sure. We check the five hypotheses of Theorem 5.2 of (DZ), with `B_(s,n) = B_s` for all `n`.

*Tail triviality.* `B_s` is not random.

*1. Marginals.* By Lemma 3, `K_(s,t) f` has the law of the KPZ fixed point from `f` after time `t - s`. (Their condition is printed with `t` for `t - s`; the proof uses `t - s`.)

*2. Independence.* `K^T_(t,r)` uses only rings after `tT`, and `K^T_(s,r')` with `r' <= t` only rings before. Independence passes to the limit.

*3. Comparability.* Let `f` in `H_s`, `g` in `H_r`. For `s = r` the difference `g - f` is bounded. For `s < r`, `K_(s,r) f` has the law of a function that is at least `f(X) + 𝓛(X,s;X,r) >= -(A+2+s)|X| - C(1+|X|)^(1/2) - C'`, by (DL). And `g(X) <= -(A+2+r)|X| + C''`. So `sup (g - K_(s,r) f)` is finite.

*4. Order.* Let `s <= r < t`, `f` in `H_s`, `g` in `H_r`. We show `K_(r,t) g <= K_(s,t) f` almost surely on the event `𝒢 = { g <= K_(s,r) f }`. For `s = r` it is the order of the rule. Let `s < r` and `δ > 0`. On `𝒢`, by uniform convergence on `[-M,M]`, we have for all large `T`

    g <= K^T_(s,r) f + δ      (4.1)

on `[-M,M]`. Lemma 4, with `q' = A+2+s` and some `q` between `q'` and `A+2+r`, says `K^T_(s,r) f > -q|X|` for all `|X| >= M`, up to a probability that tends to 0 if `T -> infinity`, then `M -> infinity`; and `g(X) <= -q|X|` for `|X| >= M` if `M` is large. So the probability that `𝒢` happens and (4.1) fails somewhere on the line tends to 0 as `T -> infinity`. Suppose that (4.1) holds on the whole line. Let `h_r` be the height at time `rT` that has come from `[f]`; it has grown by about `(r-s)T/2`. Let `e` be the smallest even whole number that is at least `(r-s)T/2 + δ (T/2)^(1/3)`. Then (4.1) says that the height function `h_r - e` lies below the rescaled `-g`, so it lies below `[g]`. By order, and since even shifts commute with the rule, the same holds at time `tT`: what has come from `[f]`, minus `e`, lies below what has come from `[g]`. The centring removes `(r-s)T/2`, and the rounding costs at most `2 (T/2)^(-1/3) <= 2δ` for large `T`. So `K^T_(r,t) g <= K^T_(s,t) f + 3δ`. (For fixed `T`, that (4.1) on the whole line implies this is a property of the joint law of the three functions, so it survives the change of the probability space in Skorokhod's theorem.) Let `T -> infinity`, then `δ -> 0`.

*5. Shifts.* `[f+c]` lies between two shifts of `[f]` by even whole numbers that differ from `-c` in rescaled units by at most `4 (T/2)^(-1/3)`. So `K_(s,t)(f+c) = K_(s,t) f + c`.

Theorem 5.2 of (DZ) now gives a directed landscape `𝓛` such that almost surely, for all `s < t` in `𝒫` and `f` in `H_s`,

    K_(s,t) f (X) = sup over Y of ( f(Y) + 𝓛(Y,s;X,t) ).      (4.2)

## 5. The given starts

Fix `i`, write `s = s_i`, `f = -𝔥^i`, and let `t > s` be in `𝒫`. Let `g` in `H_s` with `g < f` everywhere. As `g` falls with slope `A+2+s > A+1` on both sides and `f >= -A(1+|X|)`, the given start lies below `[g]` for all large `T`: on a compact set by uniform convergence, outside by the bound `A(1+|X|)`. By order `K^T_(s,t) g <= K^T_i(t)`, so `K_(s,t) g <= K_i(t)`. For each `Y` the supremum of `g(Y)` over these countably many `g` is `f(Y)`: take `g` close to `f` at `Y` and falling steeply on both sides. With (4.2)

    K_i(t)(X) >= sup over Y of ( f(Y) + 𝓛(Y,s;X,t) )     for all X.

By Lemma 3 both sides have the same law. Two random functions that are ordered and have the same law are equal almost surely (compare them at rational `X`). So `K_i(t)` is given by the formula of the theorem, with the same `𝓛` for all `i` and all `t`. Every subsequence has a further subsequence with this limit law, so the whole family converges. ∎

## Remarks

1. The rings enter through four properties only: each start alone evolves by `R(k,c)`; order is kept; shifts by even whole numbers commute with the noise; the noise in disjoint stretches of time is independent, and its law does not change with time. So every other way to drive all starts together that has these properties has the same limit.
2. Lemma 1 is where the exact solution of corners is used once more. It is an identity for all `k` and `c`, and it controls all places at the same time, so that no estimate for far places had to be summed over the places.
