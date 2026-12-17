---
rg: 2
id: transitive-mixing-can-exceed-diameter-squared-proof
kind: route
title: Count the trips between opposite places and add up one character over all lamps
target: mixing-on-transitive-graphs-can-exceed-diameter-squared
requires: []
---

# Proof

**The first answer to Question 8 is not this one.** Kaiwen Jin answered it before us, in
[*Slow Mixing on Vertex-Transitive Graphs of Bounded Diameter*](https://github.com/MColbrook/AIM/pull/206), public since
3 December 2026, with graphs whose degree `2^r` tends to infinity. We learned of that paper on 17 December 2026, after this
proof was written. What is proved here is the case of bounded degree: degree 4. Jin's proof works in a similar way. Words in three
letters take the place of the lamps, two different exchanges of letters must act in turn, each change brings a letter closer
to random only by a factor 2, and the test is the frequency of one letter with Chebyshev's inequality. In Jin's graphs the
changes are rare because only one of the `2^r` edges at a vertex makes them. Here they are rare because the two generators
act at places far apart, and so degree 4 is enough.

**Where the ideas come from.** The groups with these generators are the groups `Γ(h, 3, 2h)` of J. Brieussel, *About the
speed of random walks on solvable groups* (arXiv 1505.03294, 2015, Section 2.2). The idea to place the two lamp generators
far apart is from there, and so is the idea to count how often a lamp changes from one generator to the other, as `N_x` does
in part 2 (proof of Lemma 3.1 there, for the speed of walks on infinite groups). What is added here, for these graphs, is
the comparison of the mixing time with the diameter.

Notation as in the claim. In `(g, z)(g', z') = (x -> g_x g'_(x-z), z + z')` the generator `alpha` is `a` at the place 0,
and `beta` is `b` at the place `h`. The four generators are different from each other and from 1, and the set is closed
under inverses. The walk is lazy: with probability 1/2 it stays, with probability 1/8 it uses a given generator. It starts
in the identity. Places are counted modulo `m`, and `x - h = x + h`.

## 1. The diameter

`S_3 = {1,a}{1,b}{1,a} = {1,b}{1,a}{1,b}`, because the six elements are `1, a, b, ab, ba, aba = bab`.

Let `(g, z)` be a target. Send the walker from 0 to the right for `3h - 1` steps, through the places
`0, 1, ..., m-1, 0, ..., h-1`. The lamp `x` can be changed by `alpha` when the walker is at `x`, and by `beta` when they
are at `x - h`.

- For `0 <= x < h` this happens in the order `alpha` (step `x`), `beta` (step `x + h`), `alpha` (step `x + m`).
- For `h <= x < m` it happens in the order `beta` (step `x - h`), `alpha` (step `x`), `beta` (step `x + h`).

So each lamp can be brought to the state `g_x` with at most three letters. After that the walker goes to `z` in at most
`h` steps. In total `D <= 3h + 3m + h = 5m`. On the other hand the walker alone needs `h` steps to the opposite place, so
`D >= m/2`. In particular the graph is connected.

## 2. The lower bound

**The coins.** Realise one step of the walk like this. With probability 1/4 the walker moves, left or right with equal
chance. With probability 3/8 the step has *type A*: a coin with success probability 1/3 is thrown, and `alpha` is used if
it succeeds. With probability 3/8 the step has *type B*: the same with `beta`. This is the lazy walk, since
`(3/8)(1/3) = 1/8` and `(3/4)(2/3) = 1/2`.

Fix a time `t`. Let `F` be the information about all moves and all types up to time `t`, without the coins. Each coin
belongs to exactly one lamp. So, given `F`, the lamps are independent, and the lamp `x` is a product, in the order of
time,

    g_x = c_1^(e_1) c_2^(e_2) ... c_n^(e_n),

where the letters `c_i` in `{a, b}` are determined by `F` and the `e_i` are independent with `P(e_i = 1) = 1/3`. Let `N_x`
be the number of blocks of equal letters in `c_1 ... c_n`.

**One lamp.** Let `rho` be the representation of `S_3` on the plane as the symmetries of a triangle. `rho(a)` and
`rho(b)` are reflections; let `u, v` be unit vectors on their axes with `<u, v> = 1/2`. Put `f(g) = <u, rho(g) u>`. Then
`|f| <= 1`, and the mean of `f` over `S_3` is 0.

*Lemma.* `E[f(g_x) | F] >= 2^(-N_x - 1)`.

Proof. For a letter `c` with axis vector `w_c` we have
`M_c := E[rho(c^e)] = (2/3) I + (1/3) rho(c)`. This is the identity on the axis and `1/3` on the orthogonal line. So
`M_c^k w = 3^(-k) w + (1 - 3^(-k)) <w, w_c> w_c`. Let `K` be the cone of all `s u + t v` with `s, t >= 0`; its angle is
60 degrees. Let `w` be in `K`. Then `<w, w_c> >= |w|/2`, so `M_c^k w` is in `K`, and
`|M_c^k w| >= <M_c^k w, w_c> = <w, w_c> >= |w|/2`. Now `E[rho(g_x) | F]` is a product of `N_x` such powers. It sends `u`
to a vector of `K` of length at least `2^(-N_x)`, and the scalar product of this vector with `u` is at least half its
length. ∎

**The number of blocks.** Lift the walker's path on the ring to a path `Z` on the integers, `Z_0 = 0`. Let
`q = ceil(h/2)`. Let `s_0 = 0`, and let `s_(i+1)` be the first time after `s_i` at which `Z` has distance `q` from
`Z_(s_i)`. Let `J` be the number of `i >= 1` with `s_i <= t`.

*Lemma.* `N_x <= J + 1` for all lamps `x` at the same time.

Proof. Take the first step of each block of `x`. At one of two consecutive such times the walker is at `x`, at the other
at `x + h`. So between them `Z` changes by at least `h`. If no `s_i` lay between them, `Z` would stay at distance at most
`q - 1` from one point, and it would change by at most `2(q - 1) <= h - 1`. So between two consecutive block beginnings
there is always a time `s_i`, `i >= 1`. ∎

*Lemma.* For each integer `k >= 1` and each `t <= k m^2/32` we have `P(J >= k) <= 3/k`.

Proof. One step of `Z` has mean 0 and variance 1/4. By Kolmogorov's inequality `Z` reaches the distance `q` within `q^2`
steps with probability at most `(q^2/4)/q^2 = 1/4`. So the differences `s_(i+1) - s_i` are independent and each is larger
than `q^2` with probability at least 3/4. By Chebyshev's inequality, with probability at least
`1 - (3k/16)/(k/4)^2 = 1 - 3/k` at least `k/2` of the first `k` differences are larger than `q^2`. Then
`s_k > k q^2/2 >= k m^2/32 >= t`, since `q >= m/4`. ∎

**All lamps together.** Let `k` be the integer part of `(1/4) log_2 m`, and let `t <= k m^2/32`. Consider
`S = sum over x of f(g_x)`.

- Under the uniform distribution the lamps are independent, `S` has mean 0 and variance at most `m`. So
  `P(S >= m^(3/4)/4) <= 16 m^(-1/2)`.
- For the walk at time `t` we have `J <= k - 1` with probability at least `1 - 3/k`. Then all `N_x <= k`, and
  `E[S | F] >= m 2^(-k-1) >= m^(3/4)/2`. Given `F` the lamps are independent, so the variance of `S` is at most `m`, and
  `P(S < m^(3/4)/4 | F) <= 16 m^(-1/2)`.

So the distance in total variation between the walk at time `t` and the uniform distribution is at least

    1 - 3/k - 32 m^(-1/2).

This tends to 1. Hence `t_mix(G_m) >= k m^2/32` for all large `m`, which is at least `c m^2 log m`. With `Delta = 4` and
`D <= 5m` we get `t_mix/(Delta D^2) >= k/3200`, and this tends to infinity. So no constant works, already
for degree 4. ∎

## 3. The upper bound

It is not needed for this conclusion, but it shows that the order is exact.

**One lamp.** The representations of `S_3` are the trivial one, the sign and `rho`. Given `F`, the mean of the sign of
`g_x` is `3^(-n)`, where `n >= N_x` is the number of its coins. Let `r` be the norm of `M_a M_b`. Then `r < 1`: `M_b` keeps
the length only of the vectors on the line of `v`, and `M_a` shortens these. For `i, j >= 1` we have
`M_a^i M_b^j = M_a^(i-1) (M_a M_b) M_b^(j-1)`, and the outer factors have norm at most 1, so this product has norm at most
`r`; the same holds with `a` and `b` exchanged. So the norm of `E[rho(g_x) | F]` is at most `r^(floor(N_x/2))`. By
Plancherel the chi-square distance of the lamp `x` from uniform, given `F`, is at most `C_1 r_1^(N_x)` with constants
`C_1` and `r_1 < 1`.

**The number of blocks from below.** Now let `T_0 = 0`, and let `T_(j+1)` be the first time after `T_j` at which `Z` has
distance `m` from `Z_(T_j)`. The differences are independent, with mean `4 m^2`, and their tails fall exponentially on the
scale `m^2`. In each period `[T_j, T_(j+1))` the walker visits all places. Consider a lamp `x`. After the first visit to `x`
in the period the next step has type A with probability 3/8, and after the first visit to `x + h` the next step has type B
with probability 3/8, independently (strong Markov property; the walker does not move in such a step, so it belongs to the
period). If both happen, the period contains a change of the letter for the lamp `x`. So after `L` periods `N_x` is at least a binomial variable with parameters `L` and `9/64`.

Take `L = C_2 log m` and `t = C_3 m^2 log m`. If `C_2` is large and `C_3` is large compared with `C_2`, then with
probability `1 - o(1)` there are at least `L` periods up to time `t`, and all `m` lamps have
`C_1 r_1^(N_x) <= m^(-2)`. For such `F` the product over all lamps of `1 + C_1 r_1^(N_x)` is `1 + O(1/m)`. So, given `F`,
the lamps together have distance `o(1)` from uniform.

**The walker.** The walker's place at time `t` is determined by `F`, and its distribution is `o(1)`-close to uniform on
the ring, since `t/m^2` tends to infinity. Averaging over `F` gives that `(g, z)` is `o(1)`-close to uniform. So
`t_mix(G_m) <= C_3 m^2 log m` for large `m`. ∎
