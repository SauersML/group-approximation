---
rg: 2
id: number-of-towers-that-locate-a-point-in-a-ball-pf
kind: route
title: Heights at bounded distance from a tower form an interval, so towers add their information and do not multiply it
target: number-of-towers-that-locate-a-point-in-a-ball
requires: []
---

## 1. Few towers mean polynomial growth

For `g` in `B_n` the distance `d(b, g)` lies between `|b| - n` and `|b| + n`. So it takes at most `2n+1` values, and `k` distances take at most `(2n+1)^k` values together. Each occurs for at most `M` elements. []

## 2. Virtually `Z^d`

By part 1 and since `|B_n| >= c n^d`, we have `τ_M(n) >= d` for all large `n`: if `τ_M(n) <= d-1`, then `|B_n| <= M(2n+1)^{d-1}`.

Let `A` be a normal subgroup of finite index, isomorphic to `Z^d` and written additively.

**Lemma 1 (Burago's theorem for this case).** *There are a norm on `A ⊗ R` and a constant `C` with `| |a| - ‖a‖ | <= C` for all `a` in `A`.*

*Proof.* Clearly `|2a| <= 2|a|`. We show `|2a| >= 2|a| - C_1`. Let `s_1...s_L` be a shortest word for `2a`, let `g_i = s_1...s_i = α_i r_i` with `α_i` in `A` and `r_i` from a finite set of representatives, `r_0 = r_L = 1`. Join the points `α_0 = 0, α_1, ..., α_L = 2a` in `A ⊗ R` by straight segments. By a well-known consequence of the theorem of Borsuk and Ulam (for a point `x` of the sphere `S^d` cut `[0, L]` into pieces of the lengths `L x_i^2` and give them the signs of the `x_i`; see D. Burago, *Periodic metrics*, 1992) there are at most `d` disjoint intervals in `[0, L]` over which this path makes the total step `a`, half of the whole. Move the ends of the intervals to integers. This changes the total step by a bounded amount. Call the union of the intervals `U`. The complement of `U` is a union of at most `d+1` intervals with total step `a` as well, up to a bounded amount. For one of the two, say `U`, the total length is at most `L/2`, since the two share the `L` letters. For an interval `[i, j]` the element `r_i (s_{i+1}...s_j) r_j^{-1}` is `α_j - α_i`. So the product of these elements over the intervals of `U` is `a` up to a bounded element, and it has length at most `L/2 + C_1/2`. So `|a| <= |2a|/2 + C_1/2`.

Hence `‖a‖ = lim |2^i a|/2^i` exists and differs from `|a|` by at most `C_1`. It satisfies `‖2a‖ = 2‖a‖`, the triangle inequality and `‖-a‖ = ‖a‖`, if the generating set is symmetric (we may assume this, the length counts letters and their inverses). From `‖2^i a‖ = 2^i‖a‖` and the triangle inequality one gets `‖ma‖ = m‖a‖` for all `m >= 1`: we have `‖ma‖ <= m‖a‖`, and for `2^i > m` also `2^i‖a‖ <= ‖ma‖ + (2^i - m)‖a‖`. So it extends to a seminorm on `A ⊗ R`. It is a norm, since `|a| >= ε|a|_1` for some `ε > 0`, where `|a|_1` is the length in a basis of `A` (`A` has finite index, so it is not distorted). []

A norm on `R^d` is differentiable almost everywhere. The derivatives `D_v` at the points `v` where it is differentiable span the dual space: if `x` were in the kernel of all of them, then `‖v + x‖ = ‖v‖` for almost all `v`, hence for all `v`, and `x = 0`. So there are `v_1, ..., v_d` with linearly independent derivatives `D_1, ..., D_d`. For given `n` let `n'` be `n` plus the greatest length of a representative, let `t` be large and `b_i` in `A` at bounded distance from `t v_i`. As the norm is differentiable at `v_i`, `‖t v_i + w‖ - t‖v_i‖` tends to `D_i(w)` for `t -> ∞`, uniformly for bounded `w`. Use this for `w = b_i - t v_i - x` and for `w = b_i - t v_i`: `‖b_i - x‖ - ‖b_i‖ + D_i(x)` tends to 0, uniformly for `x` in `A ∩ B_{n'}`.
Every `g` in `G` is `x r` with `x` in `A` and `r` from a finite set of representatives. So `d(b_i, g)` differs from `|x - b_i|` by a bounded amount, and `|x - b_i|` from `‖b_i‖ - D_i(x)` by at most `C + 1`. So if `g = xr` and `g' = x'r'` in `B_n` have the same distances to `b_1, ..., b_d`, then `|D_i(x) - D_i(x')| <= C_2` for all `i`, with `C_2` independent of `n`. For given `x` this leaves at most `M` elements `g'`, with `M` independent of `n`. So `τ_M(n) <= d`. []

## 3. The Heisenberg group

Write the elements as `(x, y, z)` with `(x, y, z)(x', y', z') = (x + x', y + y', z + z' + yx')`. The generators are `a = (1, 0, 0)` and `b = (0, 1, 0)`. Multiplication from the right by `a^{±1}` changes `x` by `±1` and `z` by `±y`; by `b^{±1}` it changes `y` by `±1`. So a word is a path in the plane, and `z` is the sum of the heights `y` of its `a`-steps, with sign. The central elements are `(0, 0, m)`.

**Lemma 2.** *For given `x, y, l` the set `I_l(x, y)` of all `z` with `|(x, y, z)| <= l` is empty or an interval of integers.*

*Proof.* Consider first the words with given numbers of the letters `a, a^{-1}, b, b^{-1}`. One gets from each of them to each other by exchanging neighbouring letters. Such an exchange changes `z` by 0 or `±1`. So the values of `z` for these words form an interval. Now consider all words of length at most `l` that end over `(x, y)`. Such a word has `|x| + p` letters of one of the kinds `a^{±1}` and `p` of the other, and in the same way `|y| + q` and `q`, with `|x| + |y| + 2p + 2q <= l`. The word `(aa^{-1})^p (bb^{-1})^q a^x b^y` is one with these numbers, and it represents `a^xb^y`. So all the intervals contain the same number, and their union is an interval. []

**Lower bound.** Let `s` be the integral part of `n/4`. The words `b^s a^s b^{-s} a^{-s}` and `b^{-s} a^s b^s a^{-s}` have length `4s <= n` and represent `(0, 0, s^2)` and `(0, 0, -s^2)`. By Lemma 2 all `(0, 0, m)` with `|m| <= s^2` are in `B_n`.
Let `g` be a tower and `f(m) = d(g, (0,0,m)) = |g^{-1}(0,0,m)|`. The first two coordinates of `g^{-1}(0,0,m)` do not depend on `m`, and the third is `m` plus a constant. So by Lemma 2 the set of all `m` with `f(m) <= l` is empty or an interval, for every `l`. For `|m| <= s^2` the values of `f` lie between `|g| - n` and `|g| + n`. If `f(m) != f(m+1)`, then for some `l` in this range exactly one of `m`, `m+1` belongs to the set for `l`. Each `l` causes this for at most two `m`. So `f` changes at most `4n + 2` times between `-s^2` and `s^2`. Therefore `k` towers cut the `2s^2 + 1` elements `(0,0,m)` into at most `k(4n+2) + 1` runs on which all distances are constant, and

`2s^2 + 1 <= M(k(4n+2) + 1)`.

For `M <= n` and large `n` this gives `k >= n/(40M)`. []

**Upper bound.** Let `n` be large and `1 <= M <= n`. For `(x, y, z)` in `B_n` we have `|x|, |y| <= n` and `|z| <= n^2`.

*Two towers give `x` and `y`.* If `x', y' >= 0` and `0 <= z' <= x'y'`, then `|(x', y', z')| = x' + y'`: the monotone paths `a^{x'}b^{y'}` and `b^{y'}a^{x'}` have the values 0 and `x'y'`, and one gets from one to the other by exchanging neighbours. In the same way `|(x', -y', z')| = x' + y'` for `-x'y' <= z' <= 0`. Let `N` (here a number) be much larger than `n^2` and `h` the integral part of `N^2/2`.
For `g_1 = (-N, -N, h)` we have `g_1^{-1}(x, y, z) = (x + N, y + N, z - h + N(x + N))`. The last coordinate is `N^2/2` up to an error of size at most `2Nn`, so it lies between 0 and `(x+N)(y+N)`, and the distance is `2N + x + y`.
For `g_2 = (-N, N, -h)` we have `g_2^{-1}(x, y, z) = (x + N, y - N, z + h - N(x + N))`. The last coordinate is `-N^2/2` up to `2Nn`, so it lies between `-(x+N)(N-y)` and 0, and the distance is `2N + x - y`.

*The lowest heights.* For `x', y' >= 0` let `-A_j` be the least `z` in `I_{x'+y'+2j}(x', y')`, `j >= 0`. So `A_0 = 0`, `A_j` does not decrease with `j`, and for `z' <= 0` the length of `(x', y', z')` is `x' + y' + 2j` for the least `j` with `A_j >= -z'`. We need two estimates.

(i) `A_j >= jx'`, by the word `b^{-j}a^{x'}b^{y'+j}`.

(ii) `A_{j+1} - A_j <= max(x', y') + 2j + 2`. Take a word of length `x' + y' + 2j + 2` with the least value `-A_{j+1}`; we may assume that it has exactly this length, by adding pairs `aa^{-1}`. It contains a letter and its inverse, `a` and `a^{-1}` or `b` and `b^{-1}`. Remove one letter `a` and one letter `a^{-1}`, at the heights `y_1` and `y_2`. The heights of the other `a`-steps do not change. So `z` changes by at most `|y_1 - y_2|`, and this is at most the number of the letters `b^{±1}`, at most `y' + 2j + 2`. Or remove one `b` and one `b^{-1}`. Then the heights of the `a`-steps between them change by 1, so `z` changes by at most the number of the letters `a^{±1}`, at most `x' + 2j + 2`. The new word has length `x' + y' + 2j` and ends over `(x', y')`. So `-A_j <= -A_{j+1} + max(x', y') + 2j + 2`.

*The towers for `z`.* Let `h_i = 10n^2 + iM` and `t_i = (-2n, -2n, h_i)`, for `0 <= i <= q`, where `q` is the least integer with `qM >= 24n`. For `g = (x, y, z)` in `B_n`

`t_i^{-1}g = (x', y', z_i')`, `x' = x + 2n`, `y' = y + 2n`, `z_i' = z + 2nx' - h_i`.

So `n <= x', y' <= 3n`, and `z_i' = z_0' - iM`, and `-10n^2 <= z_0' <= n^2 + 6n^2 - 10n^2 < 0`. The distance from `t_i` to `g` is `x' + y' + 2j(i)`, where `j(i)` is the least `j` with `A_j >= -z_0' + iM`. As `z_0' < 0 = -A_0`, we have `j(0) >= 1` and `A_{j(0)-1} < -z_0' <= A_{j(0)}`. By (i) `(j(0)-1)n < 10n^2`, so `j(0) - 1 < 10n`, and by (ii) `A_{j(0)} < -z_0' + 3n + 20n + 2 <= -z_0' + 24n <= -z_0' + qM`. So `j(q) > j(0)`. Let `i` be the least index with `j(i) > j(0)`. Then

`-z_0' + (i-1)M <= A_{j(0)} < -z_0' + iM`.

The distances to `g_1` and `g_2` give `x` and `y`, so `x'`, `y'` and all numbers `A_j`. The distances to the `t_i` give all `j(i)`, so `j(0)` and `i`. Hence `z_0'`, and with it `z`, is known up to `M` possibilities. The number of towers is `2 + q + 1 <= 24n/M + 4`. []

## 4. The last term of the lower central series is cyclic

Let `γ` be the last non-trivial term of the lower central series of `N`, generated by `z`, and `γ'` the term before it (`γ' = N` if `N` has class 2). `γ` is generated by the commutators of elements of `N` and `γ'`. So there is `u` in `γ'` that is not central in `N`. For `x` in `N` the element `x^{-1}uxu^{-1}` lies in `γ`; let it be `z^{φ(x)}`. As `γ` is central in `N`, `φ: N -> Z` is a homomorphism. It is not 0, and `φ(z) = 0`.

**Lemma 3.** *There is `C` with `| |gz^m| - |g| | <= C` for all `g` in `N` and all `m` with `|m| <= |φ(g)|`.*

*Proof.* Let `g = s_1...s_L` be a shortest word and `g_j = s_{j+1}...s_L`, so `g_0 = g` and `g_L = 1`. Choose `r_j` from a finite set with `r_jg_j` in `N`, `r_0 = r_L = 1`. Put `a_j = φ(r_jg_j)`. Then `a_0 = φ(g)`, `a_L = 0`, and `a_j - a_{j+1} = φ(r_j s_{j+1} r_{j+1}^{-1})` is bounded by some `E`, since only finitely many elements occur here. Now

`s_1...s_j · r_j^{-1}ur_j · g_j · u^{-1} = g · (r_jg_j)^{-1}u(r_jg_j)u^{-1} = g z^{a_j}`.

So `|gz^{a_j}| <= |g| + C_1`. Every `m` between 0 and `φ(g)` differs from some `a_j` by at most `E`, so `|gz^m| <= |g| + C`. The same with `u^{-1}` in the place of `u`, for which `φ` changes its sign, gives this for `m` between 0 and `-φ(g)`. As `φ(gz^m) = φ(g)`, we may apply the result to `gz^m` and `-m` and get `|g| <= |gz^m| + C`. []

Let `b_1, ..., b_k`, `k >= 1`, be towers. Write `b_i = b_i'r_i` with `b_i'` in `N` and `r_i` from a finite set. For `x` in `N` and `|m| <= |φ(x) - φ(b_i')|` Lemma 3 for `b_i'^{-1}x` shows that `d(b_i, xz^m)` and `d(b_i, x)` differ by at most `C'`, where `C'` does not depend on `b_i` and `x`. Fix `y` in `N` with `φ(y) != 0`. For an integer `n >= k` let `ρ >= 0` be the integral part of `(n/k - 1)/2`. For given `i` there are at most `2ρ + 1 <= n/k` integers `t` with `|φ(y^t) - φ(b_i')| < ρ`. So together at most `n` of the `n+1` numbers `t = 0, ..., n` are excluded, and there is one with `|φ(y^t) - φ(b_i')| >= ρ` for all `i`. The elements `y^tz^m` with `|m| <= ρ` are different, since `z` has infinite order. They lie in the ball of radius `C''n`, `C'' = |y| + |z|`. Their distances to the `k` towers take at most `(2C'+1)^k` values together. So, if the towers locate all points of `B_{C''n}` up to `M` possibilities,

`2ρ + 1 <= M(2C'+1)^k`.

If `k <= c log n` with `c log(2C'+1) < 1/2`, then the right side is at most `M n^{1/2}`, and the left side is at least `n/k - 2`. This is impossible for large `n`. So `τ_M(C''n) > c log n` for large `n`. As `τ_M` does not decrease with `n`, the statement holds for all large radii with a smaller `c`. The number `c` depends on `C'` and `C''`, not on `M`. []

## 5. Free groups

Let `r >= 2` be the rank, and let `s` be so large that `(2r-1)^s > M`. For `n > s` let `v` be a vertex of the Cayley tree at distance `n - s` from 1, and let `T_v` be the set of all vertices `w` for which `v` lies between 1 and `w`. If no tower lies in `T_v`, then the way from each tower to each point of `T_v` goes through `v`. So the `(2r-1)^s > M` vertices of `T_v` at distance `s` from `v`, which lie in `B_n`, have the same distances to all towers. This is not allowed. So every `T_v` contains a tower. These sets are disjoint, and there are `2r(2r-1)^{n-s-1}` of them, which is at least `c|B_n|`. QED
