---
rg: 2
id: one-transformation-far-from-all-finite-rank-proof
kind: route
title: "Cut the orbits of any transformation into intervals of the lengths that T knows"
target: one-transformation-far-from-all-finite-rank
requires:
  - no-quantitative-dye-theorem
---

We use Section 2 of `no-quantitative-dye-theorem-proof`: the construction of `T`, that it is ergodic, and that it has entropy 0. The rest is self-contained. We may assume that `φ` is nondecreasing and unbounded; otherwise take `φ_*(t) = inf over s >= t of φ(s)`.

## 1. The transformation

Let `m_i = 2^i`, `σ_i = 2^(-i)`, `τ_i = 2^(-4i)`, `φ_i(t) = φ(t/i)`. Build `T` as in that section, but let the *sizes* there be the powers of 2; no odometer is given. So for `j = i + 1`:

- a block of level `j` and type `k`, `1 <= k <= m_j`, has length `H_j` and consists of consecutive *periods* of length `P_(j,k)`; each period consists of `m_i` *runs* of length `R_(j,k) = P_(j,k)/m_i`, and the blocks of level `i` in the `l`-th run have type `l`. All types of one level have the same measure;
- **(a)** `v_i/φ_j(D) <= τ_j` and `v_i D <= τ_j R_(j,1)` for some `D = D_(j,0) >= 1`;
- **(b)** `P_(j,k) ( 1/φ_j(√u) + 3/√u ) <= τ_j` for `u = u_(j,k)`, `1 <= k < m_j`;
- **(c)** `u_(j,k)/φ_j(D) <= τ_j` and `u_(j,k) D <= τ_j R_(j,k+1)` for some `D = D_(j,k) >= 1`, `1 <= k < m_j`;
- **(d)** `P_(j,m_j) <= τ_j H_j`;

and `v_1 = 1`, `v_j = u_(j, m_j - 1)`. The numbers `v_i, u_(j,1), ..., u_(j,m_j - 1)` are powers of 2; we call them the *sizes of stage `j`*, and put `u_(j,0) = v_i`. By (a), (b) and (c) `√u_(j,k+1) >= 3 P_(j,k+1)/τ_j >= u_(j,k)/τ_j`, and the same for `u_(j,1)` and `v_i`. So each size is at most `τ_j` times the next one of stage `j`.

## 2. Bad points

Let `S` be an ergodic transformation that is `φ`-integrably orbit equivalent to `T`. We may think that both act on `(X, μ)` with the same orbits, `T x = S^(α(x)) x`, `S x = T^(β(x)) x`, and `μ(|α| > s) <= A/φ_j(s)`, `μ(|β| > s) <= A/φ_j(s)` for all `j >= C` with `φ_j(s) > 0`, for some constants `A` and `C`.

Let `j >= max(C, 2)`, `i = j - 1`. Let `N_j` be the set of all points `x` for which at least one of the following holds:

- for `u = u_(j,k)`, `D = D_(j,k)` with some `0 <= k < m_j`: `|β(S^q x)| > D` for some `|q| <= u`;
- for some `0 <= k < m_j`: `ℓ_j(x) > k`, and `x` has distance at most `u_(j,k) D_(j,k)` from an end of its run;
- `x` has distance at most `u_(j,k) D_(j,k)` from an end of its block of level `j`, for some `0 <= k < m_j`;
- for `u = u_(j,k)` with some `1 <= k < m_j`: `|α(T^q x)| > √u` for some `|q| <= P_(j,k)`.

For each `k` these sets have measure at most `3u A/φ_j(D) <= 3A τ_j`, `2τ_j`, `2τ_j` and `3 P_(j,k) A/φ_j(√u) <= 3A τ_j`. So `μ(N_j) <= m_j (6A + 4) τ_j = (6A + 4) 2^(-3j)`.

A *piece of length `u`* is a set `{S^p y : 0 <= p < u}`. A piece whose length is a size of stage `j` is *`j`-bad* if more than the fraction `σ_j/4` of its points lies in `N_j`.

**(2.1)** *Let `Q` be a piece of length at most `u_(j,k)`, `0 <= k < m_j`, with a point `x` that is not in `N_j`. Then `ℓ_j` is constant on `Q`. If `ℓ_j(x) > k`, then `Q` is contained in one run of the block of level `j` of `x`, and `ℓ_i` is constant on `Q`.* All points of `Q` are of the form `T^a x` with `|a| <= u_(j,k) D_(j,k)`.

**Lemma 1.** *Let `Q` be a piece that is not `j`-bad.*

1. *If `Q` has length `v_i`, then `ℓ_i` is constant on `Q`.*
2. *If `Q` has length `u_(j,k)` and `ℓ_j > k` on `Q`, then `ℓ_i` is constant on `Q`.*
3. *If `Q` has length `u = u_(j,k)`, `k >= 1`, and `ℓ_j = k` on `Q`, then for each `l` at most the fraction `1/m_i + σ_j` of the points of `Q` has `ℓ_i = l`.*

*Proof.* 1 and 2 follow from (2.1); in case 1 `ℓ_j(x) > 0` always holds. For 3 let `x` be a point of `Q` that is not in `N_j` and whose position in `Q` has distance at least `τ_j u` from both ends. This holds for all but the fraction `σ_j/4 + 4τ_j` of `Q`, since `τ_j u >= 1`. The period of `x` consists of points `T^q x` with `|q| < P_(j,k)`. As `x` is not in `N_j`, `T^q x = S^b x` with `|b| <= P_(j,k) √u <= τ_j u`, by (b). So the period of `x` is contained in `Q`. In a period `ℓ_i` takes each value with the same frequency. So the fraction in question is at most `1/m_i + σ_j/4 + 4τ_j <= 1/m_i + σ_j`. ∎

## 3. Pieces of different type look different

Let `i_0 >= max(C, 5)`. Give `x` the colour `ℓ_(i_0)(x)`. Let `v'_(i_0) = 1` and `v'_i = v_i` for `i > i_0`. A *standard interval* of length `u` is a set `{au, ..., au + u - 1}` with an integer `a >= 0`. For an interval `I` and points `y, y'` let `d_I(y, y')` be the fraction of the `p` in `I` for which `S^p y` and `S^p y'` have different colours. Let `f_j(I, y)` be the fraction of those `p` in `I` that lie in a standard interval `I' ⊂ I`, whose length is a size of stage `j`, and for which the piece `{S^q y : q in I'}` is `j`-bad. Let `D_(i_0) = 1`, `D_(i+1) = D_i (1 - 1/m_i - σ_(i+1))`; so `D_i >= 3/4`. "On `I` at `y`" means: on the set of all `S^p y`, `p` in `I`.

**Lemma 2.** *Let `i >= i_0` and `j = i + 1`.*

- **(A)** *Let `I` be a standard interval of length `v'_i`. If `ℓ_i` has a constant value on `I` at `y` and a different constant value on `I` at `y'`, then `d_I(y, y') >= D_i - sum over i_0 < j' <= i of (f_(j')(I, y) + f_(j')(I, y'))`.*
- **(B)** *Let `1 <= k < m_j`, and let `I` be a disjoint union of standard intervals of length `u_(j,k)`. If `ℓ_j = k` on `I` at `y` and `ℓ_j` has a constant value `k' > k` on `I` at `y'`, then `d_I(y, y') >= D_j - sum over i_0 < j' <= j of (f_(j')(I, y) + f_(j')(I, y'))`, where only the standard intervals of length at most `u_(j,k)` are counted in `f_(j')`.*

*Proof.* (A) for `i = i_0` is clear: `I` is one point. *(A) for `i` implies (B) for `j = i + 1`.* Cut `I` into its standard intervals `I_a` of length `u_(j,k)` and these into standard intervals `I_(a,b)` of length `v'_i`. Call `(a,b)` good if `I_(a,b)` lies in no standard interval of a length `v'_i <= u <= u_(j,k)`, `u` a size of stage `j`, that is `j`-bad for `y` or `y'`. Let `(a,b)` be good. By Lemma 1, `ℓ_i` has one value `l'` on `I_a` at `y'`, at most the fraction `1/m_i + σ_j` of `I_a` at `y` has `ℓ_i = l'`, and `ℓ_i` is constant on `I_(a,b)` at `y`. So for fixed `a` at most the fraction `1/m_i + σ_j` of all `b` is good and has the value `l'` at `y`. For the other good pairs use (A). For the rest use `d >= 0`. Taking the mean gives

    d_I(y, y')  >=  D_i (1 - 1/m_i - σ_j - f_j(I, y) - f_j(I, y'))  -  sum over i_0 < j' <= i of ( f_(j')(I, y) + f_(j')(I, y') ),

and `D_i <= 1`. *(B) for `j` implies (A) for `j`,* if one takes for `k` the smaller one of the two values and exchanges `y` and `y'` if necessary: since `k < k' <= m_j`, a standard interval of length `v_j` is a union of standard intervals of length `u_(j,k)`. ∎

## 4. The contradiction

Suppose that `S` has local rank at least `c > 0`. Apply the definition to partitions `P` that are finer than the partition by the colour, with all sets of `P` smaller than a given number, and with small `ε`. For some `p` at least the part `1 - ε` of `S^p E` lies in one set of `P`. So `μ(E)` is small, and `h >= c/μ(E)` is large. So there are such `h, E, w` for the partition by the colour with `h` as large as we like and `ε = 1/20`. Let `y, y'` be independent random points of `E`, with the normalized measure. With `I = {0, ..., h-1}` the mean of `d_I(y, y')` is less than `1/10`. We show that it is larger than `1/2` if `i_0` and then `h` are large.

For every set `N` the mean of the fraction of those `p` in `I` with `S^p y` in `N` is at most `μ(N)/(h μ(E)) <= μ(N)/c`, because the sets `S^p E` are disjoint. This has three consequences.

- **(4.1)** The mean of `f_j(I, y)` is at most `(4 m_j/σ_j) · μ(N_j)/c <= (4/c)(6A + 4) 2^(-j)`: for each of the `m_j` sizes of stage `j` the bad intervals contain at most `4/σ_j` times as many points as their part in `N_j`. The sum over all `j > i_0` is at most `1/40` for a suitable `i_0`, since `A` and `c` do not depend on `i_0`.
- **(4.2)** The probability that all `S^p y`, `p` in `I`, lie in `N_j` is at most `μ(N_j)/c`.
- **(4.3)** The probability that `ℓ_j` is constant on `I` at `y` with a given value is at most `1/(c m_j)`.

Fix this `i_0`. Let `h` be so large that there are `j > i_0 + 1` and `1 <= k < m_j` with `u_(j,k) <= h <` the next size; the next size is `u_(j,k+1)` for `k < m_j - 1`, and `u_(j+1,1)` for `k = m_j - 1`. For `h -> ∞` also `j -> ∞`. Let `i = j - 1`. In the following "almost surely" means: with a probability that tends to 1 for `h -> ∞`.

*Case 1: `k <= m_j - 2`.* By (4.2) and (2.1) for `u_(j,k+1)`, almost surely `ℓ_j` is constant on `I` at `y`, with a value `κ`, and constant at `y'`, with a value `κ'`; and if `κ >= k + 2`, then also `ℓ_i` is constant on `I` at `y`, with a value `l`; the same for `y'` and `l'`. By (4.3) almost surely `κ != κ'`, neither of them is `k` or `k + 1`, and `l != l'` if both are defined.

- *Both are at least `k + 2`.* Then `l != l'`. Cut `I` into standard intervals of length `v_i` and a rest, which has at most the fraction `v_i/h <= τ_j`. Use Lemma 2 (A) for each of them.
- *One is at most `k - 1`.* Let `κ < κ'`. Cut `I` into standard intervals of length `u_(j,κ)` and a rest, which has at most the fraction `u_(j,κ)/u_(j,k) <= τ_j`. Use Lemma 2 (B).

*Case 2: `k = m_j - 1`.* Now `v_j <= h < u_(j+1,1)`. By (4.2) and (2.1) for `j + 1` and `u_(j+1,1)`, almost surely `ℓ_(j+1)` is constant on `I` at `y`, and by (4.3) its value is almost surely at least 2. Then `ℓ_j` is constant on `I` at `y`, with a value `κ`. The same holds for `y'` and `κ'`. By (4.3) almost surely `κ != κ'`, and both are at most `m_j - 2`. Let `κ < κ'`. Cut `I` into standard intervals of length `u_(j,κ)` and a rest, which has at most the fraction `u_(j,κ)/v_j <= τ_j`. Use Lemma 2 (B).

So in all cases, with a probability that tends to 1, `d_I(y, y') >= 3/4 - 2τ_j - sum over i_0 < j' <= j of 2 (f_(j')(I, y) + f_(j')(I, y'))`; the factor 2 covers that the cut intervals are not all of `I`. By (4.1) the mean of `d_I(y, y')` is at least `3/4 - 4/40 - o(1) > 1/2`. This contradicts the bound `1/10`. ∎
