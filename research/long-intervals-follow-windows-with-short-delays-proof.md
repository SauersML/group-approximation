---
rg: 2
id: long-intervals-follow-windows-with-short-delays-proof
kind: route
title: "Trapezoids of all sizes, side by side, cover nearly every place"
target: long-intervals-follow-windows-with-short-delays
requires: []
---

Setting as in `long-intervals-follow-windows-with-short-delays`. The construction is that of Lemma 6 in J. Bérard, [arXiv:2106.07219](https://arxiv.org/abs/2106.07219), with other numbers. `𝒜` is the alphabet and `q = |𝒜|`. Intervals are finite sets of consecutive whole numbers, and `dist(z, S)` is the distance of the place `z` from the set `S` of places.

## 1. A window with enough time

For `k >= 1` let `T(k)` be the least whole number with `g T(k) >= B k log(k+3) + k log q + k`. It does not decrease in `k`, and `T(k) <= a k log(k+3)` with `a = (B + log q + 1 + g)/g`, since `log(k+3) >= 1`. If `J` has length `k`, then for all starts `x, y` the laws at time `T(k)` differ on `J` by at most `q^(-k) exp(-k)` in total variation, so also for every single word `w` on `J`.

Let `λ(w)` be the minimum over all starts `x` of the probability of `w` on `J` at time `T(k)`. It is a minimum over finitely many cases, since only the letters of the start within distance `r T(k)` of `J` matter. For a fixed start `y` we have `λ(w) >= P_{T(k)}(y, w) - q^(-k) exp(-k)`. Sum over the `q^k` words: `λ` has total mass at least `1 - exp(-k)`. So the word on `J` can be drawn like this: with a probability of at least `1 - exp(-k)` from the law proportional to `λ`, *without looking at the start*, and otherwise from the rest of the law that belongs to the start.

## 2. Trapezoids

Fix the final time `t`. For an interval `J` of length `k` with `T(k) <= t` let

`Z(J) = { (z,s) : t - T(k) <= s <= t, dist(z,J) <= r(t-s) }`.

The *top row* is the part with `s = t - T(k)`. If `(z,s)` lies in `Z(J)` below the top row, then all `(z', s-1)` with `|z'-z| <= r` lie in `Z(J)`. So, given the letters in the top row, the letters below it are drawn with the randomness of `Z(J)` alone. As the rule does not depend on the time, Section 1 applies to the time from `t - T(k)` to `t`.

**Lemma 1.** *Let `J_1, ..., J_N` be intervals with `T(|J_i|) <= t` such that the sets `Z(J_i)` are pairwise disjoint. Then the processes from all starts can be run together so that for every `i`, with a probability of at least `1 - exp(-|J_i|)`, the word on `J_i` at time `t` is the same for all starts.*

*Proof.* Outside the sets `Z(J_i)` and in their top rows, draw every letter from the letters at the time before with a uniform random number of its own, the same number for all starts; the letters at time 0 are those of the start. For each `i`, as soon as the top row of `Z(J_i)` is known, draw the word on `J_i` at time `t` as in Section 1, and then the other letters below the top row from their conditional law, given the top row and this word. All this uses random numbers of its own for each `i`, the same for all starts. A letter outside may depend on letters inside some `Z(J_i)` at the time before; these are known by then, since they depend only on the top row, which is earlier still. For each start the result has the law of the process: on a finite set of places and times after 0 that contains with every letter those on which it depends, and each `Z(J_i)`, as far as it lies after time 0, wholly or not at all (every finite set lies in such a set), this law is the product of the transition probabilities, and the factors that belong to `Z(J_i)` below its top row together make up the law of these letters, given the top row. ∎

## 3. Where trapezoids fit

For an interval `I` let `Δ(I) = { (z,s) : s <= t, dist(z, Z∖I) > r(t-s) }`. This is a triangle with base `I`. For disjoint `I, I'` the sets `Δ(I), Δ(I')` are disjoint, since `(z,s)` in `Δ(I)` implies that `z` is in `I`.

**Lemma 2.** *Let `J` be an interval inside `I` with `dist(J, Z∖I) > 2r T(|J|)`, and let `I'`, `I''` be the parts of `I` to the left and to the right of `J`. Then `Z(J)`, `Δ(I')` and `Δ(I'')` are pairwise disjoint subsets of `Δ(I)`.*

*Proof.* Let `(z,s)` be in `Z(J)`. Then `dist(z, Z∖I) >= dist(J, Z∖I) - r(t-s) > 2rT(|J|) - r(t-s) >= r(t-s)`. So `Z(J)` lies in `Δ(I)`. The two triangles do so because `I'` and `I''` are parts of `I`. If `(z,s)` were in `Z(J)` and in `Δ(I')`, then `dist(z, Z∖I') <= dist(z,J) <= r(t-s)`, against the definition of `Δ(I')`. The same holds for `I''`. ∎

Let `b = 4ra + 3`, and for `m >= 1` let `k(m)` be the whole part of `m/(b log(m+3))`. Suppose `k = k(m) >= 1`. Then `k <= m`, and

`k + 4rT(k) + 2 <= b k log(k+3) <= b k log(m+3) <= m`.

So in every interval `I` of length `m` there is an interval `J` of length `k(m)` in the middle, so that both parts `I', I''` have length at least `2rT(k)+1`. This `J` fulfils the condition of Lemma 2. The parts have lengths between `(m-k-1)/2` and `(m-k+1)/2`. The second number is at most `m/2`. The first is at least `m/4` for `m >= 4`, since `k <= m/7` and `1 <= m/4`. The number `m/log(m+3)` grows with `m`, so `k(m)` does not decrease.

## 4. The share that is not covered

Fix `m_0 >= 4` with `k(m_0) >= 1`. Start with an interval `I` of length `m >= m_0`. Put the interval `J` of Section 3 into it, then do the same with the two parts `I'` and `I''`, and so on. Leave every part of length less than `m_0` as it is. By Lemma 2 the trapezoids of all intervals `J` that are used are pairwise disjoint and lie in `Δ(I)`. The largest needs a time `T(k(m)) <= m/4`.

For a part `I` that occurs here let `φ(I)` be the share of its places that are not covered at the end by one of the intervals `J`. If `I` is shorter than `m_0`, then `φ(I) = 1`. Otherwise let `m'` be its length. Of its places `m' - k(m')` lie in `I'` or `I''`, so

`φ(I) <= (1 - k(m')/m') max( φ(I'), φ(I'') )`.

Start with the whole interval of length `m` and always go on to the part with the larger `φ`, until a part is shorter than `m_0`. Let `m = m_1 > m_2 > ... > m_h >= m_0` be the lengths of the parts before that one. Then the share that is not covered is at most the product of the `1 - k(m_j)/m_j`. Each part has at least a quarter of the length of the part before. So `m_h < 4 m_0`, `m_(h-1) < 16 m_0`, and so on, and `4^h > m/m_0`.

We have `k(m_j)/m_j >= c/log(m_j+3)` with `c = 1/(2b)`, since the whole part of a number `>= 1` is at least half of it. Let `H` be the least whole number with `4^H >= m/m_0`, so `h >= H`, and let `u = log(m_0+3)`. The `i`-th of the lengths, counted from the end, is at most `4^i m_0`, and `log(4^i m_0 + 3) <= 2i + u`. All factors are at most 1, so we may keep only the last `H` of them. So the share that is not covered is at most

`product over i = 1, ..., H of (1 - c/(2i+u)) <= exp( -c sum_i 1/(2i+u) ) <= ( (2+u)/(2H+2+u) )^(c/2)`.   (1)

## 5. End of the proof

By Lemma 1 the mean number of places in a used interval `J` at which the letter depends on the start is at most `|J| exp(-|J|)`. Since all used intervals have length at least `k(m_0)`, the mean number in all of them together is at most `m exp(-k(m_0))`.

Let `0 < ε <= 1/2`. First take `m_0` with `exp(-k(m_0)) <= ε/4`; a constant times `log(1/ε) loglog(1/ε + 3)` is enough. So `u` is at most a constant times `loglog(1/ε + 3)`. Then take `H` so large that the right side of (1) is at most `ε/4`: a power of `1/ε` is enough. Put `m = 4^H m_0`. Cut the given interval of length `n` into pieces of length `m` and a rest shorter than `m`, and do the construction in every piece. The triangles over different pieces are disjoint, so Lemma 1 applies to all intervals `J` in all pieces together. All trapezoids fit into the time if `t >= m/4`. If also `n >= 2m/ε`, the mean number of places with a letter that depends on the start is at most `(ε/4)n + (ε/4)n + m <= εn`. Both conditions hold if `t` and `n` are at least `exp((1/ε)^C)` with a suitable `C`.

If `nu` is stationary, choose one start with the law `nu`, independently of all other random numbers. At time `t` this process has the law `nu`, and it differs from the process with the start `x` only at places where the letter depends on the start.

*The case `log C_n <= B n`.* Now let `T(k)` be the least whole number with `g T(k) >= Bk + k log q + k`. Then `T(k) <= ak` with the same `a`, and Sections 1 and 2 hold as before. Let `k(m)` be the whole part of `m/b`, and `m_0 >= b`. Then `k + 4rT(k) + 2 <= bk <= m` for `k = k(m)`, and `k <= m/7`, so Section 3 holds, too. In Section 4 every factor is at most `1 - 1/(2b)`, and the right side of (1) becomes `(1 - 1/(2b))^H`. It is at most `ε/4` if `H` is a suitable constant times `log(1/ε)`, and for `m_0` a constant times `log(1/ε)` is enough. So `m = 4^H m_0` is at most a power of `1/ε`. ∎
