---
rg: 2
id: imitation-distance-on-groups-proof
kind: route
title: The best survival of a finite table is the value of a finite game, so it cannot change slowly; blocks with integer multiplicities give all distances
target: imitation-distance-on-groups
requires:
  - imitation-order-carries-the-sofic-radical
  - every-number-from-0-to-1-is-an-imitation-share
---

"Theorem 1" and "Theorem 2" are those of `imitation-order-carries-the-sofic-radical`. Groups are countable, except for the ultraproduct in Section 5.

## 1. Parts 1 and 2

**Part 1** is Theorem 1, part 3: if `H` is sofic, then `c(G|H)` is `1` for sofic `G` and `0` for all other `G`.

**Part 2.** Let `E` be a subset of `Rad(G)` with `n` elements, and let `F` be a finite subset of `Rad(G)` that contains `1`, `E`, and all `x^(-1) y` with `x, y` in `E`. Put `c = c(G|H)` and let `eps > 0`. Theorem 2 gives a random map `f : F u FF -> Rad(H)` with `f(g) f(h) = f(gh)` for `g, h` in `F` and with `f(g) != 1` with probability at least `c - eps` for each `g != 1` in `F`. For `x != y` in `E` we have `f(x) f(x^(-1) y) = f(y)`. So `f(x) = f(y)` has probability at most `1 - c + eps`. There are `n(n-1)/2` pairs. If `(1 - c + eps) n(n-1)/2 < 1`, then with positive probability `f` is injective on `E`. By the hypothesis this holds for small `eps`. Such an `f` maps `E` to a copy of the piece `E` in `Rad(H)`. QED

## 2. Part 3: a finite game

Let `F` be a finite subset of a group with `1` in `F`. A *partial homomorphism* from `F` to a group `R` is a map `f` with `f(x) f(y) = f(xy)` whenever `x, y, xy` are in `F`. So `f(1) = 1`. Its *pattern* is the set of all `x` in `F` with `f(x) != 1`. Let `A_F(H)` be the set of the patterns of all partial homomorphisms `F -> Rad(H)`. It contains the empty set.

A random partial homomorphism matters for `v_F(H)` only through its random pattern. So `v_F(H)` is the largest `v` for which a probability measure on `A_F(H)` gives every `x != 1` in `F` a chance at least `v` to lie in the pattern. This is the value of a finite game with entries `0` and `1` that depends only on `A_F(H)`. (For `F = {1}` it is `1`.) It is rational, and it is attained by a measure with rational probabilities. As `F` has finitely many sets of subsets, only finitely many values `v_F(H)` occur when `H` varies. Also, `v_F(H)` depends only on the table of `F`, that is, on the triples `(x, y, xy)` with all three elements in `F`.

*The formula.* Let `Rad(G) = G`.

- `c(G|H) <= v_F(H)` for every finite `F` in `G` that contains `1`: restrict the random map of Theorem 2 to `F`. Its chances are at least `c(G|H) - eps` for every `eps > 0`, and `v_F(H)` is a maximum.
- `c(G|H) >= inf v_F(H)`: let `F` be finite in `G` with `1` in `F`, and let `F' = F u FF`. Take partial homomorphisms `f_1, ..., f_N : F' -> Rad(H)`, with repetitions, such that each `x != 1` in `F'` is in the pattern of at least `v_(F')(H) N` of them. The map `x -> (f_1(x), ..., f_N(x))` goes from `F'` to `H^N`, a subgroup of `H wr Sym(N)`. It is multiplicative on `F`, and each `x != 1` in `F` goes to an element at distance at least `v_(F')(H)` from `1`. Extend it to `G` by any values.

This proves part 3. The second item did not use `Rad(G) = G`, and we note it for later:

**(L)** Let `V` and `H` be groups and `a >= 0`. If `v_F(H) >= a` for every finite `F` in `V` that contains `1`, then `c(V|H) >= a`.

## 3. Part 4: no curves

**Lemma.** `v_F(K) >= v_F(H) c(H|K)` for all groups `H` and `K`.

*Proof.* We may assume that `c = c(H|K) > 0`. Let `f : F -> Rad(H)` be a random partial homomorphism with finitely many values that attains `v_F(H)`. Let `F'` be the finite set of all elements of `Rad(H)` that occur as values, together with `1`. Let `eps > 0`. Theorem 2 gives a random map `f'` from `F' u F'F'` to `Rad(K)`, which we choose independently of `f`, with `f'(g) f'(h) = f'(gh)` for `g, h` in `F'` and with `f'(g) != 1` with probability at least `c - eps` for `g != 1` in `F'`. Then `f' f` is a random partial homomorphism from `F` to `Rad(K)`, and each `x != 1` in `F` survives with probability at least `v_F(H)(c - eps)`. As `v_F(K)` is a maximum, the claim follows. QED

So if `d(H, K) < infinity`, then `v_F(H)` and `v_F(K)` are both `0`, or both are positive and the logarithms differ by at most `d(H, K)`. Only finitely many values occur. So there is `delta > 0`, which depends on `F` only, such that `d(H, K) < delta` implies `v_F(H) = v_F(K)`.

So for each `F` and each value `a` the set of all `H` with `v_F(H) = a` is open, and its complement is open too. So `v_F` is constant on connected sets of groups. It is also constant along every chain of groups with steps less than `delta`.

Let `H` and `K` be in a connected set, or joined by chains with arbitrarily small steps. Let `E` be a finite subset of `Rad(H)`, and let `F` be a finite subset of `Rad(H)` that contains `1`, `E`, all `x^(-1) y` with `x, y` in `E`. The inclusion of `F` in `Rad(H)` shows that `v_F(H) = 1`. So `v_F(K) = 1`. So there is a partial homomorphism `f : F -> Rad(K)` with `f(x) != 1` for all `x != 1` in `F`. As in Section 1 it is injective on `E`. So the piece `E` occurs in `Rad(K)`. By symmetry, `Rad(H)` and `Rad(K)` have the same finite pieces. If `Rad(H) = H` and `Rad(K) = K`, then `c(H|K) = c(K|H) = 1` by Theorem 1, part 2. QED

## 4. Part 5

If two groups have the same finite pieces, then `d = 0` by Theorem 1, part 2. If `G, H` are in `P` and `d(G, H) = 0`, then part 2 holds for every `n`, in both directions. A finite piece of the table of `G`, with the information which products are equal to which elements and which elements are different, is described by an existential sentence. So "same finite pieces" is the same as "same universal theory".

## 5. Part 6: completeness

Let `(G_n)` be a Cauchy sequence in `P`. It is enough to find a limit of a subsequence. So we may assume that `d(G_n, G_m) <= t_n` for all `m >= n`, with numbers `t_n -> 0`. Let `w` be a nonprincipal ultrafilter on the natural numbers, and let `U` be the ultraproduct of the groups `G_m` along `w`.

**(a)** *`v_E(G_n) >= exp(-t_n)` for every `n` and every finite `E` in `U` that contains `1`.* For `w`-almost all `m` there is a subset `E_m` of `G_m` with the same table as `E`. Take such an `m >= n`. As `Rad(G_m) = G_m`, the inclusion gives `v_E(G_m) = 1`. By the Lemma, `v_E(G_n) >= c(G_m|G_n) >= exp(-t_n)`.

**(b)** *For every `n` and every finite `F` in `G_n` that contains `1` there are finitely many homomorphisms from `G_n` to `U`, with rational probabilities, such that each `x != 1` in `F` survives with probability at least `exp(-t_n)`.* Let `F = F_1`, `F_2`, ... be an increasing sequence of finite sets with union `G_n`. For `m >= n` let `B_j(m)` be the set of all intersections of `F` with the pattern of a partial homomorphism `F_j -> G_m`. For each `j` there are only finitely many possibilities for `B_j(m)`. So there is a set `B_j` with `B_j(m) = B_j` for `w`-almost all `m`. As a partial homomorphism on `F_(j+1)` restricts to one on `F_j`, the sets `B_j` decrease. So they are equal to one set `B` for all large `j`.

*The game on `B` has a value at least `exp(-t_n)`.* Take a large `j` and `m >= n` with `B_j(m) = B`. By the Lemma `v_(F_j)(G_m) >= c(G_n|G_m) >= exp(-t_n)`, since `v_(F_j)(G_n) = 1`. A random partial homomorphism `F_j -> G_m` that attains this value gives a probability measure on `B` such that each `x != 1` in `F` lies in the random set with probability at least `exp(-t_n)`. The best measure on `B` can be chosen rational.

*Every `S` in `B` is the set of all `x` in `F` with `h(x) != 1`, for a homomorphism `h : G_n -> U`.* For `m >= n` let `j(m)` be the largest `j <= m` such that `S` is in `B_j(m)`, if there is one. For each `j`, `S` is in `B_j(m)` for `w`-almost all `m`. So `j(m)` tends to infinity along `w`. Let `h_m : F_(j(m)) -> G_m` be a partial homomorphism such that `S` is the set of the `x` in `F` with `h_m(x) != 1`. The ultraproduct of the `h_m` is a homomorphism `h : G_n -> U` with the required property. This proves (b).

**The limit.** For every `n` and every finite `F` in `G_n` that contains `1`, choose finitely many homomorphisms as in (b). These are countably many homomorphisms. Let `V` be the subgroup of `U` that is generated by all their images. It is countable.

- *`V` is in `P`.* Each of the images is a quotient of some `G_n`. So every homomorphism from `V` to a sofic group is trivial on each of them, and so it is trivial.
- *`c(V|G_n) >= exp(-t_n)`,* by (a) and (L), since `V` is a subgroup of `U`.
- *`c(G_n|V) >= exp(-t_n)`.* Every homomorphism `G_n -> V` has its values in `Rad(V) = V`. So the homomorphisms chosen for `F` show that `v_F(V) >= exp(-t_n)` for every finite `F` in `G_n` that contains `1`. Now use (L).

So `d(G_n, V) <= t_n`, and `V` is the limit. QED

## 6. Parts 7 and 8: blocks

Let `p_1, p_2, ...` be different primes and `D_(p_i)` the groups of `every-number-from-0-to-1-is-an-imitation-share`. For a sequence `k = (k_1, k_2, ...)` of different positive integers let `G(k)` be the finitely generated group of Section 5 of `all-imitation-shares-proof`, a subgroup of the product of the groups `D_(p_i) wr Z/k_i`. It contains the direct sum `B(k)` of the groups `D_(p_i)^(k_i)`.

**(D)** *For two such sequences `k` and `m`, `c(G(k)|G(m))` is the infimum of the numbers `min(1, m_i/k_i)`. So `d(G(k), G(m))` is the supremum of the numbers `|log k_i - log m_i|`. Also `d(G(k), B(k)) = 0`.*

*Proof.* If `m_i < k_i`, then `c(G(k)|G(m)) <= m_i/k_i` by the upper bound in Section 5 of that proof, which concerns one block at a time. For the other inequality let `m'_i = min(k_i, m_i)`. Let `F` be a finite subset of `G(k)`. There is `N` such that every element `!= 1` of `F` is not `1` in one of the first `N` factors. Let `G(k)` act on the product of the sets `T(k_i, m'_i)`, `i <= N`, as in Sections 3 to 5 of that proof. The labels lie in the direct sum of the groups `D_(p_i)^(m'_i)`, which is contained in `B(m)` and so in `G(m)`. (The numbers `m'_i` need not be different; only the `m_i` are, and this gives `B(m) <= G(m)`.) Every element `!= 1` of `F` is at distance at least the minimum of `m'_i/k_i`, `i <= N`, from `1`. For `m = k` this gives `c(G(k)|B(k)) = 1`, and `c(B(k)|G(k)) = 1` since `B(k)` is a subgroup. QED

By (D), and since every homomorphism from `B(k)` to a sofic group is trivial, every `G(k)` is at distance `0` from a group in `P`.

Let `X` be a separable metric space with distance `r`, and let `a_1, a_2, ...` be a dense sequence in `X`. (If `X` is empty there is nothing to do.) The functions `min(r(x, a_j), R)`, for `j >= 1` and integers `R >= 1`, are bounded, do not increase distances, and the supremum of `|h(x) - h(y)|` over these functions `h` is `r(x, y)`: take `R > r(x, y) + 1` and `a_j` close to `y`. Let `h_1, h_2, ...` be a sequence in which each of these functions occurs infinitely often, and let `R_i` be a bound for `h_i`, so `0 <= h_i <= R_i`.

**An error of at most `eps`.** Let `k_i(x)` be the smallest integer that is at least `N_i exp(h_i(x))`. Here the integers `N_i` satisfy `N_i >= 1/eps` and `N_(i+1) > N_i exp(R_i) + 1`. So for each `x` the numbers `k_i(x)` are different. Also `log k_i(x)` lies between `log N_i + h_i(x)` and `log N_i + h_i(x) + 1/N_i`. So `|log k_i(x) - log k_i(y)|` differs from `|h_i(x) - h_i(y)|` by at most `eps`. By (D) the distance of `G(k(x))` and `G(k(y))` differs from `r(x, y)` by at most `eps`.

**No error, if all distances `!= 0` are at least `s > 0`.** This includes all finite spaces. Let `k_i(x)` be the smallest integer that is at least `N_i exp((1 - 1/(i+1)) h_i(x))`, where `N_i >= (i+1)/s` and `N_(i+1) > N_i exp(R_i) + 1`. For `x != y`

`|log k_i(x) - log k_i(y)| <= (1 - 1/(i+1)) r(x, y) + 1/N_i <= r(x, y)`,

since `1/N_i <= s/(i+1) <= r(x, y)/(i+1)`. As each function occurs infinitely often among the `h_i`, the supremum over `i` is `r(x, y)`.

**No error, if `X` is ultrametric.** Consider all triples of a point `a_j`, a rational number `q > 0`, and two positive integers `l < m` with `log(m/l) <= q`. They form a sequence; let `(a, q, l, m)` be the `i`-th. Let `B` be the set of all `x` with `r(x, a) < q`. If `x` is in `B` and `y` is not, then `r(x, y) = r(y, a) >= q`. Put `k_i(x) = A_i m` for `x` in `B` and `k_i(x) = A_i l` for all other `x`. The positive integers `A_i` are chosen one after the other so that the values for `i + 1` are larger than those for `i`. Then `|log k_i(x) - log k_i(y)|` is `0` or `log(m/l)`, and in the second case it is at most `q <= r(x, y)`. Let `x != y`, and let `q < r(x, y)` be rational. Take `a_j` with `r(x, a_j) < q`. Then `r(y, a_j) = r(x, y) > q`. So `x` is in `B` and `y` is not, and the numbers `log(m/l) <= q` come as close to `q` as we like. So the supremum over `i` is `r(x, y)`.

**No interval and no rational numbers.** In an interval with more than one point, and in the set of rational numbers with the usual distance, any two points can be joined by chains with arbitrarily small steps. A map to `P` that preserves distances would carry these to such chains in `P`. By part 4, the images of two points would be at distance `0`.

**Part 8.** Let `N_i = 3^i`. For every sequence `e` with entries in `{1, 2}` take `k_i = e_i N_i`. These numbers are different, and by (D) two different sequences `e` give groups at distance exactly `log 2`. The second statement is part 5 of `every-number-from-0-to-1-is-an-imitation-share`: if neither of two groups is below the other, then their distance is `infinity`. QED
