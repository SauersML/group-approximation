---
rg: 2
id: quantitative-dye-theorem-proof
kind: route
title: "Two transformations take turns: one is rearranged by scissors onto a pattern, the other keeps its order, and small defects are repaired inside cells of intermediate length"
target: quantitative-dye-theorem
requires: []
---

Notation as in the claim. `[0, N)` means `{0, ..., N - 1}`. A *cut of `[0, N)` into `K` pieces* is a bijection `m` of `[0, N)` together with a partition of `[0, N)` into at most `K` intervals (the *pieces*) such that `m` is a translation on each piece. So names of length `N` are `(K, ε)`-congruent if some cut into `K` pieces respects all but at most `εN` letters. The composition of cuts into `K` and `K'` pieces is a cut into `K + K'` pieces.

## 0. Two small remarks on condition (φ)

**(0.1)** *We may assume `φ >= 1`.* If `φ` is unbounded, then `φ(N) >= 1` for all large `N`, so `φ + 1` satisfies the condition too. If `φ` is bounded, use Part A of the claim (proved in Section 6, independently of the rest) and replace `φ` by an unbounded function.

**(0.2)** *Let `T` satisfy (φ). For every finite partition `ξ`, every `ε > 0`, every `c >= 1` and every set `X'` of full measure there are a multiple `N >= 2c` of `c`, a `K >= 1` and a `y` in `X'` with `φ(N) K <= εN`, such that the `ξ`-names of length `N` of all `x` outside a set of measure `ε` are `(K, ε)`-congruent to the `ξ`-name of `y`.* Take `ε'` small and `N', K', y'` from (φ). Let `N` be the largest multiple of `c` with `N <= N'`. Restrict a cut of `[0, N')` to those `i < N` with `m(i) < N`: of every piece an interval remains. Fewer than `c` numbers in `[0, N)` are left without image and equally many without preimage; match them one by one. This gives a cut of `[0, N)` into `K' + c` pieces with at most `ε'N' + c` errors. Then replace `y'` by one of the `x` in `X'` that are congruent to it. This doubles the pieces and the errors. As `φ(N) <= φ(N')`, `K' >= 1` and `1/N' <= ε'`, everything is as wanted if `ε'` is small enough, depending on `ε` and `c`.

## 1. Tiles

Let `T_0` on `X_0` and `T_1` on `X_1` be the two transformations. They satisfy (φ), and `φ >= 1`. `R` stands for either of them, `X` for its space, `μ` for its measure. A *tile* of length `h` is a set `{b, Rb, ..., R^(h-1) b}` of `h` points; `b` is its *base*.

**(1.1)** *Let `h >= 1`, `δ > 0`, and let `Bad` be a set of measure at most `ε`. There are disjoint tiles of length `h` that cover all but measure `δ`, such that the gaps between successive tiles on an orbit are shorter than `h`, and the tiles with base in `Bad` have together measure at most `ε + δ`.* By Rokhlin's lemma there is a `B` such that `B, RB, ..., R^(h-1) B` are disjoint and cover all but `δ`. One of these `h` sets meets `Bad` in measure at most `ε/h`. Take it instead of `B`. Now fill every gap of length `G >= h` with `[G/h]` more tiles, from its left end on. The new tiles have together measure at most `δ`.

**The choices.** For each `R` fix finite partitions `P_0 <= P_1 <= ...` that generate. We construct numbers `h_n | c_n | h_(n+1)`, `δ_n`, and for each `R` a family of disjoint tiles of length `h_n`, the *`n`-tiles*, and a map `p_n` from their union `X_n` to `[0, h_n)` that is bijective on every `n`-tile. For `n = 0`: `h_0 = 1`, every point is a tile, `p_0 = 0`. Let `h_n` be given.

- `c_n >= 2 h_n` is a multiple of `h_n` with `φ(c_n) h_n <= 2^(-n) c_n`. This is possible: by (φ) there are arbitrarily large `N` with `φ(N)/N` as small as we like, and we can take the largest multiple of `h_n` below `N`.
- `δ_n > 0` with `δ_n φ(c_n) <= 2^(-n)`, and `δ_n <= ε_(n-1)` for `n >= 1`. Then the `n`-tiles are chosen for both `R` by (1.1), with `δ_n`; the set `Bad` is named below. `p_n` is defined in Section 2.
- `ε_n = 2^(-n) / (5 c_n φ(c_n))`.
- For `x` in `X_n` let `t_n(x)` be its place in its `n`-tile, so `t_n(R^j b) = j` for the base `b`. Let `ξ_n(x) = (P_n(x), t_n(x), p_n(x))`, and `ξ_n(x) = (P_n(x), *, *)` for `x` outside `X_n`. The *active* transformation of step `n` is `T_0` for even `n` and `T_1` for odd `n`. For it, and for `ξ_n`, `ε_n`, `c_n` choose `N, K, y` by (0.2). Put `h_(n+1) = N`, `K_n = K`, `y_n = y`. So

**(1.2)** `φ(h_(n+1)) K_n <= ε_n h_(n+1)`, and `h_(n+1) >= 2 h_n`.

Let `Bad` for the active transformation and level `n + 1` be the set of those `x` whose name is not congruent to that of `y_n`, and `Bad = ∅` for the other one.

*The point of the order: the defects `δ_n` of the `n`-tiles are chosen after `c_n`, but `h_(n+1)` is chosen after the `n`-tiles.*

## 2. The coordinate `p_(n+1)`

Let `W = {R^i x : 0 <= i < h_(n+1)}` be an `(n+1)`-tile with base `x`. Its *pattern* `y_W` and its cut `m_W` of `[0, h_(n+1))` into at most `K_n` pieces are:

- if `R` is active in step `n` and `x` is not in `Bad`: `y_W = y_n`, and `m_W` is a cut for which `ξ_n(R^i x) = ξ_n(R^(m_W(i)) y_n)` for all but at most `ε_n h_(n+1)` numbers `i`; the first one in a fixed list, so that everything is measurable;
- otherwise `y_W = x` and `m_W` is the identity, with one piece.

Divide `[0, h_(n+1))` into *cells* `[l c_n, (l+1) c_n)`, and each cell into *blocks* of length `h_n`. For a point `y` we define a bijection `s_y` of `[0, h_(n+1))` that maps every cell to itself. An `n`-tile `{R^j y : j in J}` of the orbit of `y` is called *whole* if the interval `J` lies in one cell. Number the whole tiles in a cell from left to right by `k = 0, 1, ...`. Then `s_y` maps the `k`-th whole tile to the `k`-th block of its cell, by means of `p_n`:

    s_y(j) = l c_n + k h_n + p_n(R^j y).

The other numbers of the cell go in increasing order to the numbers of the cell that are still free. Now put

    p_(n+1)(R^i x) = s_(y_W)( m_W(i) ).

**Kept tiles.** An `n`-tile `V = {R^i x : i in I}` that is contained in `W` is *kept* if (a) `I` lies in one piece of `m_W`; (b) `ξ_n(R^i x) = ξ_n(R^(m_W(i)) y_W)` for all `i` in `I`; (c) `m_W(I)` lies in one cell. Then `{R^j y_W : j in m_W(I)}` is an `n`-tile, since `ξ_n` contains `t_n`; it is whole by (c), and `ξ_n` contains `p_n`. So

**(2.1)** *on a kept tile `V` we have `p_(n+1) = q h_n + p_n` with an integer `q`. The `q`-th block of `[0, h_(n+1))` is the `k`-th block of a cell, and `V` corresponds to the `k`-th whole tile of `y_W` in this cell.*

**(2.2)** *Let `U_n` be the set of points that lie in no kept `n`-tile. Then `φ(c_n) μ(U_n) <= 4 · 2^(-n)`.* A point in `U_n` is outside `X_n` (measure at most `δ_n`), or outside `X_(n+1)` (at most `δ_(n+1)`), or it lies in an `(n+1)`-tile `W` and in an `n`-tile that is not contained in `W` or violates (a), or violates (b), or satisfies (a) but not (c). In each `W` there are at most `K_n + 1` tiles of the first sort, at most `ε_n h_(n+1)` of the second, and at most `h_(n+1)/c_n` of the third, since the sets `m_W(I)` are disjoint intervals. Each has `h_n` points. By (1.2) and `φ >= 1` we have `(K_n + 1)/h_(n+1) <= 2 ε_n`. So `μ(U_n) <= δ_n + δ_(n+1) + 3 ε_n h_n + h_n/c_n`. Multiply by `φ(c_n) <= φ(c_(n+1))` and use the choices.

## 3. Both transformations have the orbits of one odometer

Let `Ω` be the inverse limit of the groups `Z/h_n`, with Haar measure `λ`. We write `ω + j` for the translation by the integer `j`. For `ω` in `Ω` let `[ω]_n` in `[0, h_n)` be its residue modulo `h_n`, and let `I_n(ω) = {ω + j : -[ω]_n <= j < h_n - [ω]_n}`, the set of all `ω + j` that arise from `ω` by changing only this residue.

Since the sum of the `μ(U_n)` is finite, almost every `x` has a least number `g(x)` such that `x` is not in `U_n` for all `n >= g(x)`. For `n >= g(x)` let `V_n(x)` be the `n`-tile of `x`. Then `V_n(x)` is contained in `V_(n+1)(x)`, and `p_(n+1) - p_n` is constant on `V_n(x)` and divisible by `h_n`. So there is a unique `θ(x)` in `Ω` with `[θ(x)]_n = p_n(x)` for all `n >= g(x)`. If `x'` is in `V_n(x)` and `n >= g(x)`, then `g(x') <= n` and `θ(x') = θ(x) + (p_n(x') - p_n(x))`. As `p_n` is bijective on tiles,

**(3.1)** *`θ` maps `V_n(x)` bijectively onto `I_n(θ(x))`, and `p_n = [θ]_n` on `V_n(x)`, for all `n >= g(x)`.*

- *`θ` preserves the measure:* for `k <= n` the residue of `p_n` modulo `h_k` is uniformly distributed on `X_n`; it is equal to `[θ]_k` outside a set whose measure tends to 0 for `n -> ∞`.
- *`θ` maps the orbit of almost every `x` bijectively onto `θ(x) + Z`:* the points of `X_n` with distance at most `j` from an end of their `n`-tile, or with `p_n < j`, or with `p_n >= h_n - j`, have measure at most `4(j+1)/h_n`, and `sum of 1/h_n` is finite. So for almost every `x` the tiles `V_n(x)` exhaust the orbit of `x`, and the `I_n(θ(x))` exhaust `θ(x) + Z`.
- *`θ` is injective after removal of a null set:* let `R` be active in step `n`. Let `w_n` be the function on `[0, h_(n+1))` with `w_n(s_(y_n)(j)) = P_n(R^j y_n)`. If the base of `W` is not in `Bad`, then `P_n = w_n(p_(n+1))` at all but `ε_n h_(n+1)` points of `W`. So `P_n = w_n([θ]_(n+1))` outside a set of measure at most `2 ε_n + 2 δ_(n+1) + μ(g > n + 1)`. This tends to 0. `R` is active in infinitely many steps, and the `P_n` increase and generate. So all measurable sets are, up to null sets, preimages under `θ`.

So each of the two transformations can be transported to `(Ω, λ)` by its map `θ`. From now on `T_0` and `T_1` act on `Ω`, and almost every orbit of each is a set `ω + Z`. So they are orbit equivalent. By (3.1) the tile `V_n(ω)` is `I_n(ω)`, and `p_n = [·]_n` on it, for both of them, as soon as `n >= g(ω)`, where from now on `g` is the larger one of the two functions `g`.

## 4. How far the points are moved

Let `R` and `R'` be the two transformations, in any order, and `Rω = R'^(α(ω)) ω`. We show `∫ φ(|α|/3) dλ < ∞`. This is all we need, since the order is arbitrary.

Let `n(ω)` be the least `n >= g(ω)` such that `Rω` is in `I_n(ω)`. It is finite almost everywhere, and `n(ω) >= 1`. Let `E_n = {ω : n(ω) = n + 1}`, and let `ω` be in `E_n`. Then `W = I_(n+1)(ω)` is an `(n+1)`-tile for `R` and for `R'`. Let `x` and `x'` be its bases, `y, m` and `y', m'` the patterns and cuts of `W` for `R` and `R'`. Write

    ω = R^i x = R'^(i') x',      Rω = R^(i+1) x = R'^(i'') x'.      Then  α(ω) = i'' - i',

and since `p_(n+1)` is on `W` the residue modulo `h_(n+1)`, for `R` and for `R'`,

    [ω]_(n+1) = s_y(m(i)) = s_(y')(m'(i')),      [Rω]_(n+1) = s_y(m(i+1)) = s_(y')(m'(i'')).           (4.1)

Let `Z_n` be the set of those `ω` in `E_n` for which `i` is the last number of its piece of `m`, or `m'(i')` has distance less than `2 c_n` from an end of the image under `m'` of the piece of `i'`. As there are at most `K_n` pieces,

    λ(Z_n) <= (1 + 4 c_n) K_n / h_(n+1),     so by (1.2)    φ(h_(n+1)) λ(Z_n) <= 5 c_n ε_n <= 2^(-n).      (4.2)

**(A)** *On `E_n` we have `|α| < h_(n+1)`*, since `W` is an `(n+1)`-tile of `R'`.

**(B)** *On `E_n` outside `Z_n` we have `|α| < 2 c_n`.* Here `m(i+1) = m(i) + 1`. So `m(i)` and `m(i+1)` lie in the same cell or in neighbouring cells. The maps `s_y` and `s_(y')` preserve the cells. By (4.1) the same holds for `m'(i')` and `m'(i'')`. So `|m'(i'') - m'(i')| < 2 c_n`. Since `ω` is not in `Z_n`, `i''` is in the same piece of `m'` as `i'`. So `|i'' - i'| < 2 c_n`.

**(C)** *Let `ω` be in `E_n`, not in `Z_n`, let `ω` and `Rω` lie in kept `n`-tiles for `R` and for `R'`, and let `m(i) + 1` be not divisible by `c_n`. Then `|α(ω)| < 3 h_n`. The set of these `ω` has measure at most `1/h_n`.* Since `ω` is in kept `n`-tiles and `g(ω) <= n + 1`, we have `g(ω) <= n`. As `n(ω) > n`, the point `Rω` is not in `I_n(ω)`, which is the `n`-tile of `ω` for `R`. So `ω` is the last point of an `n`-tile of `R`, which gives the measure. The next `n`-tile of `R` begins with `Rω`. Both are kept, and `i`, `i + 1` are in the same piece. So by (2.1) they correspond to two adjacent whole tiles of `y`. These lie in the same cell, since `c_n` does not divide `m(i) + 1`. So they have numbers `k` and `k + 1` in this cell. Hence `[ω]_(n+1)` and `[Rω]_(n+1)` are in the `k`-th and in the `(k+1)`-st block of this cell. By (2.1) for `R'`, `m'(i')` and `m'(i'')` are in the `k`-th and in the `(k+1)`-st whole tile of `y'` in this cell. There is no `n`-tile between them, and gaps are shorter than `h_n`. So `|m'(i'') - m'(i')| < 3 h_n <= 2 c_n`. As in (B), `|i'' - i'| < 3 h_n`.

**The sum.** By (2.2) the set of all `ω` for which `ω` or `Rω` is in no kept `n`-tile of `R` or of `R'` has measure at most `16 · 2^(-n)/φ(c_n)`. The set of `ω` in `E_n` with `c_n | m(i) + 1` has measure at most `1/c_n`. So by (A), (B), (C) and since `φ` is nondecreasing

    ∫ φ(|α|/3) dλ  <=  sum over n >= 0 of  [ φ(h_(n+1)) λ(Z_n)  +  φ(c_n) ( 16 · 2^(-n)/φ(c_n) + 1/c_n )  +  φ(h_n)/h_n ].

The first term is at most `2^(-n)` by (4.2), the second at most `17 · 2^(-n)`, and the third is at most `ε_(n-1)` for `n >= 1`, by (1.2). So the sum is finite. This proves the theorem. ∎

*The constant.* If `t -> φ(3t)` satisfies the condition for both transformations, apply the theorem to this function. Then `φ(|α|)` and `φ(|β|)` are integrable. If `liminf φ(t)/t = 0`, then `liminf φ(3t)/t = 0`, and the same holds for `log t` in the place of `t`, and for `lim`.

## 5. A remark that is used for Parts A to D

Let `P'` be a partition with `μ(P != P') <= ε^2/16`. By Markov's inequality the names of `x` for `P` and `P'` differ in at most `(ε/4) N` letters, for all `x` outside a set of measure `ε/4`. So if the `P'`-names of any two points outside a set of measure `ε/4` are `(K, ε/2)`-congruent, then the `P`-names of any two points outside a set of measure `ε/2` are `(K, ε)`-congruent. So it is enough to consider partitions `P'` from a family that is dense for the distance `μ(P != P')`. The definition of `L_T` speaks of one point `y`. This changes only constants: two names that are `(K, ε)`-congruent to the name of `y` are `(2K, 2ε)`-congruent to each other.

## 6. Proof of Parts A to D

**A.** Let `T` be ergodic, `P` finite, and `a >= 1`. There are a divisor `g` of `a` and a set `Z` with `T^a Z = Z`, on which `T^a` is ergodic, such that the space is the disjoint union of `Z, TZ, ..., T^(g-1) Z` (up to null sets). So for almost every `x` there is an `s < g` with `T^s x` in `Z`. Consider the consecutive words of length `a` in the name of `x`, from place `s` on. By the ergodic theorem for `T^a` on `Z` every word appears among them with a frequency that does not depend on `x`. So for large `N` and for any two points outside a set of measure `ε` we can permute the words of length `a` in the names of length `N` such that all but the fraction `ε/2` of them agree. There are at most `N/a + 3` pieces, with the two remainders. So `L_T(N; P, ε) >= a/2` for all large `N`. As `a` was arbitrary, `L_T(N; P, ε) -> ∞`.

Now let `T_1, T_2, ...` be ergodic. For each `T_i` let `P_(i,1), P_(i,2), ...` be dense among the finite partitions. Choose `N_1 < N_2 < ...` such that `L_(T_i)(N_k; P_(i,j), 1/k) >= k^2` for all `i, j <= k`. Let `φ(t) = k` for `N_(k-1) < t <= N_k`, `N_0 = -1`. Then `φ(N_k)/L <= 1/k`. So by Section 5 all `T_i` satisfy (φ).

**B.** Let `T` be an ergodic isometry of a compact metric space. Replace the space by the support of the measure. Then `T` is minimal. The partitions into sets with boundary of measure 0 are dense. Let `P` be one of them. For `r > 0` let `D_r` be the set of the points whose closed ball of radius `r` is not contained in one set of `P`. For `r -> 0` the `D_r` decrease to a subset of the union of the boundaries. Choose `r` with `μ(D_r) <= ε/4`, and a `y` for which `D_r` has the right frequency along the orbit. By minimality and compactness there is an `s_0` such that for each `x` some `s <= s_0` has `T^s x` at distance at most `r` from `y`. Then `T^(s+i) x` has distance at most `r` from `T^i y` for all `i`. So `P(T^(s+i) x) = P(T^i y)`, unless `T^i y` is in `D_r`. Cut off the first `s` letters of the name of `x` and put them at the end. For large `N` this respects all but `εN` letters. So `L_T(N; P, ε) >= N/2` for all large `N`.

**C.** Let `T` be of rank one, `P` finite and `ε` in `(0, 1)`. Let `ρ > 0` be small and `r = [8/ε] + 1`. There are arbitrarily large `q` and a set `F` such that `F, TF, ..., T^(q-1) F` are disjoint, cover all but measure `ρ`, and `P` is constant on each of them up to a set of total measure `ρ`. By Section 5 we may assume that `P` is constant on them. Let `N = rq`. A *copy* in `[0, N)` is an interval `[i, i + q)` in it with `T^i x` in `F`. All numbers in `[0, N)` that are in no copy belong to points outside the tower, or are among the first `q` or the last `q`. So for all `x` outside a set of measure `√ρ` there are at least `r - 2 - √ρ r` copies, and never more than `r`. Let `x` and `y` be two such points. Map the first copies of `x` to those of `y`, one after the other, as many as both have, and the rest of `[0, N)` to the rest in increasing order. This is a cut into at most `r + 2(r + 1) <= 5r` pieces, and it respects all but `(2/r + √ρ) N <= (ε/2) N` letters. So `L_T(N; P, ε) >= N/(5r)` for infinitely many `N`.

**D.** Let `T` be the shift on `A^Z` with a product measure, where `A` is any probability space that is not a single point. By Section 5 we may assume that `P(x)` depends only on `Q(x_(-k)), ..., Q(x_k)` for a finite partition `Q` of `A` into `d >= 2` sets. Let `a = [log N/(4 log d)]` and `r = [N/a]`. The words `u_i(x) = (Q(x_(ia)), ..., Q(x_(ia+a-1)))`, `0 <= i < r`, are independent and have the same law `κ` on a set of `d^a <= N^(1/4)` words. The mean of `sum over w of |#{i : u_i = w}/r - κ(w)|` is at most `sum over w of (κ(w)/r)^(1/2) <= (d^a/r)^(1/2)`, which tends to 0. So for large `N` and for any two points `x, y` outside a set of measure `ε` we can permute the `r` intervals `[ia, ia + a)` such that all but the fraction `ε/2` of the words `u_i` agree. If they agree, then the names for `P` agree in all but at most `2k` letters of this interval, and `k/a -> 0`. So there are at most `r + 1` pieces, and `L_T(N; P, ε) >= a/2` for all large `N`. ∎
