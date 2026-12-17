---
rg: 2
id: transformations-near-odometers-are-near-each-other-proof
kind: route
title: "The proof of the quantitative Dye theorem with a price for each cut: two common words take turns over one odometer"
target: transformations-near-odometers-are-near-each-other
requires: [quantitative-dye-theorem, odometer-price-is-decided-by-names]
---

We follow the proof of `quantitative-dye-theorem`, called [Q] here, and use its Sections 1 to 3 with the changes named below. The new points are the price of the breaks, and that the pattern is a word and not the name of a point.

**Notation.** `φ` is concave, nondecreasing, `φ(0) = 0`, `φ(t)/t -> 0`. Put `ψ = 1 + φ`. So `ψ >= 1`, `ψ(s + t) <= ψ(s) + φ(t)`, `ψ(kt) <= k ψ(t)` for integers `k >= 1`, and `ψ(t)/t -> 0`. For a bijection `m` of `[0, N)` a *break* is an `i < N - 1` with `m(i+1) != m(i) + 1`, its *jump* is `|m(i+1) - m(i)|`, and

    cost(m) = (1/N) ( sum of ψ(jump) over the breaks of m  +  the same for m^(-1) ).

`d_φ(u, w)` is the minimum over `m` of `cost(m) + (1/N) #{i : u_i != w_(m(i))}`. Since `ψ >= 1`, `m` and `m^(-1)` have together at most `N cost(m)` breaks. `T_0` and `T_1` are ergodic and φ-loosely Kronecker.

## 1. The choices

**(1.0)** *Let `T` be φ-loosely Kronecker, `ξ` a finite partition, `ε > 0`, `c >= 1`. There are arbitrarily large multiples `N` of `c` with a word `w` of length `N` such that `d_φ(u, w) <= ε` for the `ξ`-names `u` of length `N` of all points outside a set of measure `ε`.* Take `N'` large and `w'` for `ε/4`, let `N` be the largest multiple of `c` with `N <= N'`, and let `w` be the beginning of `w'`. Restrict a bijection for `N'` to the `i < N` with `m(i) < N`, and match the fewer than `c` other numbers with the fewer than `c` free places. Every new break involves one of them. So there are at most `4c` new breaks, and `cost` grows by at most `4c ψ(N)/N`, apart from the factor `N'/N <= 2`; there are fewer than `c` new wrong letters. This is small for large `N'`.

As in [Q] we fix for both `R` in `{T_0, T_1}` finite partitions `P_0 <= P_1 <= ...` that generate, and construct `h_n | c_n | h_(n+1)`, `δ_n`, and for both `R` disjoint `n`-tiles of length `h_n` with union `X_n`, and maps `p_n: X_n -> [0, h_n)` that are bijective on tiles; `h_0 = 1`, `p_0 = 0`. The colour is `ξ_n(x) = (P_n(x), t_n(x), p_n(x))`, with `*` for the last two outside `X_n`. Given `h_n`, choose one after the other:

- `c_n >= 3 h_n`, a multiple of `h_n`, with `ψ(c_n) h_n <= 2^(-n) c_n`;
- `δ_n > 0` with `δ_n ψ(c_n) <= 2^(-n)`, and then the `n`-tiles by (1.1) of [Q];
- `ε_n = 2^(-n)/(100 c_n ψ(c_n))`;
- for the active transformation, that is `T_0` for even `n` and `T_1` for odd `n`, by (1.0) a multiple `h_(n+1) >= 2/ε_n` of `c_n` with `ψ(h_(n+1))/h_(n+1) <= 2^(-n)`, and a word `w_n` of length `h_(n+1)`, such that `d_φ(u, w_n) <= ε_n` for the `ξ_n`-names `u` of all points outside a set `Bad` of measure `ε_n`.

Moreover `δ_(n+1) <= ε_n`, and the active `(n+1)`-tiles with base in `Bad` have measure at most `ε_n + δ_(n+1)`.

## 2. The coordinate

Let `W = {R^i x : 0 <= i < h_(n+1)}` be an `(n+1)`-tile, and `u` the `ξ_n`-name of its base `x`. If `R` is active and `x` is not in `Bad`, let `w_W = w_n` and let `m_W` be a bijection with `cost(m_W) + (1/h_(n+1)) #{i : u_i != (w_n)_(m_W(i))} <= ε_n`, the first one in a fixed list, so that everything is measurable. Otherwise let `w_W = u` and `m_W = id`.

Cells and blocks are as in [Q]. A *`w`-tile* of a word `w` of length `h_(n+1)` is an interval of length `h_n` in which the letters of `w` have the second components `0, 1, ..., h_n - 1` in this order, and third components that are a permutation of `[0, h_n)`. Two different `w`-tiles are disjoint. A `w`-tile is *whole* if it lies in one cell. The bijection `s_w` of `[0, h_(n+1))` maps the `k`-th whole `w`-tile of each cell to the `k`-th block of this cell, by the third component of its letters, and the rest of the cell, in increasing order, to the rest of the cell. So `s_w` maps each cell to itself. Put `p_(n+1)(R^i x) = s_(w_W)(m_W(i))`.

An `n`-tile `V = {R^i x : i in I}` in `W` is *kept* if (a) `m_W` has no break between two elements of `I`, (b) there is no wrong letter at the places `i` in `I`, (c) `m_W(I)` lies in one cell. Then `m_W(I)` is a whole `w_W`-tile, and (2.1) of [Q] holds. Let `U_n` be the set of the points in no kept `n`-tile. Then

    ψ(c_n) μ(U_n) <= 4 · 2^(-n)                                                                    (2.2)

as in [Q]: in each `W` at most `ε_n h_(n+1) + 2` tiles are not contained in `W` or violate (a), and `(ε_n h_(n+1) + 2)/h_(n+1) <= 2 ε_n`; the rest of the count is the same.

*Section 3 of [Q] holds without a change*, where `P_n = f_n(p_(n+1))`, with `f_n(s_(w_n)(j))` equal to the first component of the `j`-th letter of `w_n`, takes the place of the function called `w_n` there. So we may assume that `T_0` and `T_1` act on the inverse limit `Ω` of the `Z/h_n`, with the orbits `ω + Z`, and that for `n >= g(ω)` the set `I_n(ω)` is the `n`-tile of `ω` for both, and `p_n = [·]_n` on it for both.

**Gaps.** For an `(n+1)`-tile `W` let `H_W` be the set of all `j` in whole `w_W`-tiles that are followed in the same cell by another whole `w_W`-tile, but only after a gap of more than `h_n` places. No place in such a gap is in a `w_W`-tile, since this `w_W`-tile would lie in the gap and be whole. Different tiles in `H_W` have different gaps, and each gap is longer than its tile. And `m_W` maps kept tiles to `w_W`-tiles. So `|H_W|` is at most the number of the points of `W` in no kept tile. Hence

    λ{ R^i x in W, W an (n+1)-tile : m_W(i) in H_W }  <=  μ(U_n).                                      (2.3)

## 3. The price

Let `{R, R'} = {T_0, T_1}`, `Rω = R'^(α(ω)) ω`. We show `∫ ψ(|α|) dλ < ∞`. As in [Q] let `n(ω)` be the least `n >= g(ω)` with `Rω` in `I_n(ω)`, `E_n = {n(ω) = n+1}`, and for `ω` in `E_n` let `W = I_(n+1)(ω)`, with the bases `x, x'`, the words `w, w'` and the bijections `m, m'` for `R` and `R'`. Write `ω = R^i x = R'^(i') x'`, `Rω = R^(i+1) x = R'^(i'') x'`, `j' = m'(i')`, `j'' = m'(i'')`. So `α(ω) = i'' - i'`, and

    [ω]_(n+1) = s_w(m(i)) = s_(w')(j'),        [Rω]_(n+1) = s_w(m(i+1)) = s_(w')(j'').                      (3.1)

The maps `s` move no number by `c_n` or more. So

    |j'' - j'|  <=  |m(i+1) - m(i)| + 4 c_n.                                                            (3.2)

Let `Z_n` be the set of all `ω` in `E_n` for which `m` has a break at `i`, or `m'^(-1)` has a break at a distance of at most `5 c_n` from `j'`. As the bijections have at most `ε_n h_(n+1)` breaks, `λ(Z_n) <= (1 + 11 c_n) ε_n <= 12 c_n ε_n`.

**(A)** *`∫ over Z_n of ψ(|α|) dλ <= 2^(-n)`.* In step `n` only one transformation is active; the bijection of the other one is the identity.

- *Let `m' = id`.* Then `|α| = |j'' - j'|`, and by (3.2) `ψ(|α|) <= 5 ψ(c_n)`, plus `φ(|m(i+1) - m(i)|)` if `m` has a break at `i`.
- *Let `m = id`.* Then `|j'' - j'| <= 5 c_n`. Go from `j'` to `j''` in steps of length 1 and apply `m'^(-1)`: `|α|` is at most `5 c_n` plus the sum of the jumps of `m'^(-1)` at the breaks that have distance at most `5 c_n` from `j'`. So `ψ(|α|)` is at most `5 ψ(c_n)` plus the sum of `φ` of these jumps.

Each break of `m` belongs to one `i`, and each break of `m'^(-1)` to at most `11 c_n` numbers `j'`. So the integral is at most `5 ψ(c_n) · 12 c_n ε_n + 11 c_n ε_n <= 71 c_n ψ(c_n) ε_n`.

**(B)** *On `E_n` outside `Z_n` we have `|α| <= 5 c_n`, so `ψ(|α|) <= 5 ψ(c_n)`.* For now `m(i+1) = m(i) + 1`, so `|j'' - j'| <= 5 c_n`, and `m'^(-1)` has no break between `j'` and `j''`.

**(C)** *Let `ω` be in `E_n`, not in `Z_n`, let `ω` and `Rω` lie in kept `n`-tiles for `R` and for `R'`, let `c_n` not divide `m(i) + 1`, and let `j'` not be in `H_W` (for `R'`). Then `|α| < 3 h_n`, and the set of these `ω` has measure at most `1/h_n`.* The proof is that of (C) in [Q]: `ω` is the last point of an `n`-tile of `R`, which gives the measure; `ω` and `Rω` belong to the `k`-th and the `(k+1)`-st whole `w`-tile of one cell, so by (3.1) `j'` and `j''` are in the `k`-th and in the `(k+1)`-st whole `w'`-tile of this cell. The gap between them has at most `h_n` places, since `j'` is not in `H_W`. So `|j'' - j'| < 3 h_n <= c_n`, and there is no break of `m'^(-1)` between them.

**The sum.** On `E_n` outside `Z_n` the assumptions of (C) fail on a set of measure at most `4 · 4 · 2^(-n)/ψ(c_n) + 1/c_n + 4 · 2^(-n)/ψ(c_n)`, by (2.2) and (2.3). There we use (B). As `ψ(c_n)/c_n <= 2^(-n)`,

    ∫ ψ(|α|) dλ  <=  sum over n >= 0 of ( 2^(-n) + 5 · 21 · 2^(-n) + 3 ψ(h_n)/h_n ),

and this is finite, since `ψ(h_n)/h_n <= 2^(-(n-1))` for `n >= 1`. `R` and `R'` can be exchanged. So `T_0` and `T_1` are `φ`-integrably orbit equivalent. ∎

**The corollary.** By `odometer-price-is-decided-by-names` 1 implies 4. By the theorem 4 implies 3, since every transformation that satisfies 1 satisfies 4. Odometers satisfy 1, so 3 implies 2, and 2 implies 1. ∎
