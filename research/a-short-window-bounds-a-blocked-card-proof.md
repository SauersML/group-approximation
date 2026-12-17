---
rg: 2
id: a-short-window-bounds-a-blocked-card-proof
kind: route
title: "Entropy grows by a convex function of the values at the two ends of each free link; average over the past, turn time around, and the past becomes the heat kernel, which far out is a power of the height"
target: a-short-window-bounds-how-fast-a-blocked-card-spreads
requires: [a-full-deck-mixes-abruptly-from-degree-five-hundred-on]
---

**Setting.** Notation of the claim. Blockers are not told apart, so a ring between two blocked places is not seen, and neither is one between two free places. `Φ(a,b) = (a-b) log(a/b)` for `a, b > 0`. It is convex, homogeneous of degree 1 and `>= 0`; `Φ(0,0) = 0`, and where only one of the values is 0, it is infinite. For every real `l`

    Φ(a,b)  >=  A(l) a - B(l) b,        A(l) = l+1-e^{-l},   B(l) = l-1+e^l.                               (1)

This is the supporting line at `a/b = e^l`. As on the page for `d >= 500` (its proof, section 1, formula for the rate of `H_t` in the proof of Lemma 1; the limit `h(u) = lim H_t/t` is in section 2 there)

    dH_t/dt  =  (1/d) E sum of Φ(K_t(y),K_t(x)) over the links {y,x} with both ends free at time t.            (2)

From every arrangement of the blockers the card alone is a simple random walk with rate 1, because each link at its place rings at rate `1/d` and takes it along, whatever is at the other end. Let `p_t(x,y)` be its kernel, and `f_t(n) = p_t(x,y)` for places at distance `n`.

## 1. More free places

*Proof of (a).* Let `u' < u`. Choose a random part of the free places at time 0, not `o`, so that blocked and chosen places together have density `1-u'`. Call their contents *marked*, and let `env'` be the paths of all marked contents, not told apart. So `env'` has the law of `env` for `u'`. Let `env''` tell in addition which marked contents are blockers, at each time. Given `env'`, this depends on two things only: on which of the marked contents at time 0 are blockers, and on the rings between two marked places. Both are independent of the path of the card, given `env'`. So the entropy of `Z_t` given `env''` is the same as given `env'`. And `env` is a function of `env''`, so given `env` alone the entropy is at least as large. That is `H_t(u) >= H_t(u')`. ∎

## 2. The past becomes the heat kernel

For `u = 0` the right side of (b) is 0, and `h >= 0`. So let `0 < u <= 1`. Let `t > τ` and `T = t-τ`, and let `𝒢` be the paths of the blockers during `[T,t]`. Let `π` be the law of the kinds of all places where every place, also `o`, is free with chance `u`, independently. Exchanges of contents do not change `π`, and the process is reversible for it.

*The state at time `T`.* The measure "the card at any place, each with weight 1, the others free with chance `u`" is reversible for card and blockers together. So for a set `S` of blocked arrangements

    P(Z_T = w, blockers at time T in S)  =  p_T(w,o) π(S, w is free)/u.

After time `T` the blockers and the card go on without looking back. For places `w, x` let `k(w,x)` be the chance, given the blockers during `[T,t]`, that a free content at `w` at time `T` is at `x` at time `t`. Then for every function `F >= 0` of `𝒢`

    E[ K_t(x) F ]  =  (1/u) E_π[ N(x) F ],        N(x) = sum over the free w at time T of p_T(w,o) k(w,x).       (3)

*Averaging.* By (3) with the sum over all `x`, the law of `𝒢` has the density `g = (1/u) sum_x N(x)` with respect to its law under `π`, and `g E[K_t(x)|𝒢] = N(x)/u`. By Jensen's inequality, given `𝒢`, and since `Φ` is homogeneous,

    E[ Φ(K_t(y),K_t(x)); y, x free ]  >=  (1/u) E_π[ Φ(N(y),N(x)); y, x free at time t ].                       (4)

*Time backwards.* Under `π` the blockers during `[T,t]` look the same in both directions, and `k(w,x)` is also the chance to come from `x` at time `t` back to `w`. So on the right of (4) we may put `N(x) = E[p_T(X_x,o) | env]` with `X_x` the place at time `τ` of the free content that was at `x` at time 0, and "free at time 0". The chance that `y` and `x` are both free is `u²`. With (2)

    dH_t/dt  >=  (u/d) sum over the links {y,x} of  E^{yx}[ Φ( E[p_T(X_y,o)|env], E[p_T(X_x,o)|env] ) ],          (5)

where in `E^{yx}` the places `y, x` are free at time 0 and the others are free with chance `u`.

## 3. Far away the heat kernel is a power of the height

In each link let `y` be the end nearer to `o`, and `n >= 1` the distance of `x` from `o`. There are `dD^{n-1}` links for each `n`. Let `r` be the distance up to which `l` looks. For `n > r+1` take an isomorphism of the whole tree onto the tree with the fixed end which carries `y` to `p`, `x` to `c`, and `o` to the place `n-1` steps above `p`. It exists, and it carries the law of kinds and rings to the same law. So it turns `l` into a function `l_{yx}` of the paths of the blockers near `y`. As long as a path from `y` or `x` does not reach `o`, each step towards `o` becomes a step upwards, and each other step a step downwards. For the other links put `l_{yx} = 0`; then (1) says `Φ >= 0`. By (1) and (5), and because `l_{yx}` is a function of `env`,

    dH_t/dt  >=  (u/d) sum over the links of E^{yx}[ A(l_{yx}) p_T(X_y,o) - B(l_{yx}) p_T(X_x,o) ].                (6)

Let `R > r+1`, and let `σ` be the number of steps of the card in question up to time `τ`. It has a Poisson law with mean `τ`. Let `m` be a bound for `|A(l)|` and `|B(l)|`.

* *Many steps, `σ > R`.* The walk is symmetric. So the sum over all places `y` of `E[p_T(X_y,o); σ > R]` is `P(σ > R)`. Each place is in `d` links. So these terms are together at most `2md P(σ > R)`, for every `T`.
* *Links near `o`, `n <= R+1`.* These are finitely many, and each term is at most `2m max_j f_T(j)`. This tends to 0 for `T -> infinity`.
* *The others, `n > R+1` and `σ <= R`.* The path does not reach `o`, and the distance from `o` at time `τ` is `n-1-j`, if `j` is the height reached, with `p` at height 0. This holds for the card from `y` and for the one from `x`. The law of `l`, `σ` and `j` does not depend on `n`. For each fixed `j`

      sum over n > R+1 of dD^{n-1} f_T(n-1-j)  =  D^{1+j} · (sum over i > R-j of dD^{i-1} f_T(i))  ->  D^{1+j}       (T -> infinity),

  since the sum over all `i >= 1` is `1-f_T(0)`, and each single term tends to 0. So these terms tend to `D E[(A(l) 𝓗(X_p)) ; σ <= R] - D E[(B(l) 𝓗(X_c)); σ <= R]`.

Now let `T -> infinity` and then `R -> infinity`. As `𝓗 <= D^σ`, the means converge, and (6) gives

    liminf of dH_t/dt  >=  (uD/d) E[ A(l) 𝓗(X_p) - B(l) 𝓗(X_c) ].

Since `h(u) = lim H_t/t`, this is (b). ∎

*Why the best bound does not get worse with `τ`.* If `l` belongs to `τ`, use the same `l` for `τ' > τ`. From every arrangement the card is a simple random walk and `𝓗` is harmonic for it. So `E[𝓗(X_p) | everything up to τ]` does not change between `τ` and `τ'`, and the bound is the same.
