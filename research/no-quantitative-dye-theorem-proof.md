---
rg: 2
id: no-quantitative-dye-theorem-proof
kind: route
title: "Repeat the same blocks at very different speeds: a tile of the odometer sees one block type in one place and all types in the other"
target: no-quantitative-dye-theorem
requires: []
---

Let `φ: [0,∞) -> [0,∞)` be nondecreasing and unbounded, and let `S` be an odometer. We construct `T`, and then show that it is not `φ`-integrably orbit equivalent to `S`. For `i >= 1` put

    m_i = 2^i,     σ_i = 2^(-i),     τ_i = 2^(-4i),     φ_i(t) = φ(t/i).

## 1. Tiles of the odometer

There are numbers `1 = h_0 | h_1 | h_2 | ...`, tending to infinity, and sets `E_0 ⊃ E_1 ⊃ ...` such that for each `n` the space is the disjoint union of the levels `S^p E_n`, `0 <= p < h_n`, `S^(h_n) E_n = E_n`, and all these levels together generate the measurable sets. The numbers `h_n` are called *sizes*. An *`S`-tile of size `h_n`* is a set `{S^p y : 0 <= p < h_n}` with `y` in `E_n`; the *position* of `S^p y` is `p`. A tile of size `h_(n+1)` is a disjoint union of tiles of size `h_n`. So two `S`-tiles are disjoint, or one contains the other. The set of points with a given position in tiles of size `u` has measure `1/u`.

## 2. The transformation `T`

`T` is built by cutting and stacking without spacers. At stage `i` the space is divided into `m_i` towers, the *types* `1, ..., m_i`, all with the same height `H_i` and the same width. Stage 1 consists of 2 towers of height `H_1 = 1`. For the step from `i` to `j = i + 1` we choose integers `r_1 < r_2 < ... < r_(m_j)` and a common multiple `N` of them. The new tower of type `k`, `1 <= k <= m_j`, is made of columns of the old towers, in the order

    ( 1^(r_k) 2^(r_k) ... m_i^(r_k) )^(N/r_k),

where `l^r` means `r` columns of type `l` on top of each other. (This pattern is due to J. Feldman, Israel J. Math. 24 (1976), 16-38; the choice of the numbers below is different from his.) Every new tower contains `N` columns of each old type. So the widths fit, and `H_j = m_i N H_i`.

A *block of level `i`* is a piece of an orbit of `T` that runs once through a tower of stage `i`; it has `H_i` points and a type. Almost every orbit is divided into blocks of level `i`, for every `i`. Let `ℓ_i(x)` be the type of the block of level `i` that contains `x`. A block of level `j = i + 1` and type `k` is divided into *runs*: `r_k` consecutive blocks of level `i` of the same type. A run has the length `R_(j,k) = r_k H_i`. Put `P_(j,k) = m_i R_(j,k)`. The function `ℓ_i` has the period `P_(j,k)` inside the block, and

**(2.1)** *among `P_(j,k)` consecutive points of a block of level `j` and type `k`, exactly the fraction `1/m_i` has `ℓ_i = l`, for every `l`.*

**`T` is ergodic, free, and has entropy 0.** Let `L` be a level of a tower of stage `i`. For `j > i` every block of level `j` meets `L` in the same number of points, so in the fraction `μ(L)` of its points. By the ergodic theorem for `T` and `T^(-1)`, for almost every `x` the averages of `1_L` over the blocks of level `j` that contain `x` converge to the conditional expectation of `1_L` on the invariant sets. So this is the constant `μ(L)`. The levels `L` generate, so `T` is ergodic. Since `H_i -> ∞`, almost no point is periodic. An orbit piece of length `H_j` is covered by two blocks of level `j`. So it has at most `H_j m_j^2` different names with respect to the partition into the levels of stage `i`, for `j >= i`. Since `m_j <= H_j`, the entropy is 0.

**The choice of the numbers.** Let `v_1 = 1`. Let stage `i` and a size `v_i` be given, and `j = i + 1`. We choose one after the other:

- **(a)** `D` with `v_i/φ_j(D) <= τ_j`, and then `r_1` with `v_i D <= τ_j R_(j,1)`.
- For `k = 1, ..., m_j - 1`, when `r_k` is chosen:
  - **(b)** a size `u_(j,k)`, not smaller than the sizes chosen before, with `P_(j,k) ( 1/φ_j(√u_(j,k)) + 3/√u_(j,k) ) <= τ_j`;
  - **(c)** `D` with `u_(j,k)/φ_j(D) <= τ_j`, and then `r_(k+1) > r_k` with `u_(j,k) D <= τ_j R_(j,k+1)`.
- **(d)** `N`, a common multiple of all `r_k`, with `P_(j,m_j) <= τ_j H_j`.

These choices depend only on `φ` and on the sizes of `S`. Put `v_j = u_(j, m_j - 1)`. All this is possible since `φ_j` is unbounded and there are arbitrarily large sizes. We have `v_i | u_(j,1) | u_(j,2) | ... | v_j` and `v_j -> ∞`.

## 3. What an integrable orbit equivalence gives

Suppose that `T` and `S` are `φ`-integrably orbit equivalent. Then we may think that they act on the same space `(X, μ)` with the same orbits, `T x = S^(α(x)) x`, `S x = T^(β(x)) x`, and that there are `C` and `A` with

    ∫ φ(|α|/C) dμ + ∫ φ(|β|/C) dμ  <=  A  <  ∞.

For `j >= C` and `φ_j(s) > 0` we get `μ(|α| > s) <= A/φ_j(s)` and `μ(|β| > s) <= A/φ_j(s)`, since `φ_j(s) <= φ(s/C)`. The *`T`-diameter* of a finite subset of an orbit is the largest `|a|` such that `x` and `T^a x` are in it. Let `u` be a size and `j >= C`.

**(3.1) Tiles are short.** *The union of the tiles of size `u` with `T`-diameter larger than `uD` has measure at most `u A/φ_j(D)`.* Such a tile contains a point with `|β| > D`.

**(3.2) Tiles are thick.** *The set of all `x` such that `Tx` is not in the tile of size `u` that contains `x` has measure at most `A/φ_j(√u) + 3/√u`.* If `|α(x)| <= √u`, then the position of `x` is smaller than `√u` or at least `u - √u`. There are at most `2√u + 1` such positions.

## 4. The bad sets

Let `i_0 >= max(C, 4)`; it will be chosen below. Put `v'_(i_0) = 1` and `v'_i = v_i` for `i > i_0`. Let `j > i_0` and `i = j - 1`. Let `Z_j` be the union of the following `S`-tiles.

1. For `i > i_0`: the tiles of size `v_i` on which `ℓ_i` is not constant.
2. For `1 <= k < m_j`: the tiles of size `u_(j,k)` on which `ℓ_j > k` everywhere and `ℓ_i` is not constant.
3. For `1 <= k < m_j`: the tiles `Q` of size `u_(j,k)` on which `ℓ_j = k` everywhere, and such that for some `l` more than the fraction `1/m_i + σ_j` of the points of `Q` has `ℓ_i = l`.

**Lemma 1.** `μ(Z_j) <= 3 (A + 2) 2^(-2j)`.

*Proof.* *1 and 2.* Let `Q` be such a tile, of size `u`, with `T`-diameter at most `uD`, where `D` is the number from (a) or (c). Let `x` be in `Q`. There is a `y` in `Q` with `ℓ_i(y) != ℓ_i(x)`. So the run that contains `x` ends between `x` and `y`. Hence `x` has distance at most `uD` from an end of its run. The length of this run is at least `R_(j,1)` in case 1, and at least `R_(j,k+1)` in case 2, since `ℓ_j(x) > k`. So the set of these `x` has measure at most `2 τ_j`. The tiles with larger `T`-diameter have measure at most `A τ_j` by (3.1). So for each kind of tile, and for each `k`, the measure is at most `(A + 2) τ_j`.

*3.* Let `P = P_(j,k)`, `u = u_(j,k)`, and let `M` be the set of all `x` such that `T^a x` is not in the tile of size `u` that contains `x`, for some `0 <= a < P`, or such that `x, Tx, ..., T^(P-1) x` do not all lie in the same block of level `j`, where we only count blocks of type `k`. If `T^a x` is outside the tile of `x`, there is a first step `b < a` at which the orbit leaves the tile, and then `T^b x` lies in the set of (3.2). So by (3.2), (b) and (d)

    μ(M) <= P ( A/φ_j(√u) + 3/√u ) + P/H_j <= (A + 2) τ_j.

Let `Q` be a tile of size `u` with `ℓ_j = k` everywhere. For `0 <= a < P` the points `y` of `Q` with `ℓ_i(y) = l` are of the form `T^a x` with `x` in `Q`, or `T^(-a) y` is not in `Q`. The number of the latter is at most the number of `y` in `Q` with `T^(-a) y` not in `Q`, which is equal to the number of `x` in `Q` with `T^a x` not in `Q`. So

    #{y in Q : ℓ_i(y) = l}  <=  #{x in Q : T^a x in Q, ℓ_i(T^a x) = l} + #{x in Q : T^a x not in Q}.

Take the mean over `0 <= a < P`. By (2.1) a point `x` of `Q` outside `M` contributes exactly `1/m_i`. A point in `M` contributes at most 1. So the fraction of points of `Q` with `ℓ_i = l` is at most `1/m_i + |Q ∩ M|/|Q|`, for all `l`. If `Q` is as in 3, then `|Q ∩ M| > σ_j |Q|`. So the union of these `Q` has measure at most `μ(M)/σ_j <= (A + 2) τ_j/σ_j`.

Together `μ(Z_j) <= (A + 2) τ_j (1 + m_j + m_j/σ_j) <= 3 (A + 2) τ_j m_j/σ_j = 3 (A + 2) 2^(-2j)`. ∎

## 5. Tiles of different type look different

Give the point `x` the colour `ℓ_(i_0)(x)`. For an `S`-tile `V` of size `v` let `W(V)` be the sequence of the colours at the positions `0, ..., v - 1`. For two tiles of the same size let `d(V, V')` be the fraction of positions at which `W(V)` and `W(V')` differ. Let `f_j(V) = |V ∩ Z_j|/|V|`. A tile `V` of size `v'_i`, `i >= i_0`, is *pure of type `k`* if `ℓ_i = k` on all of `V`. Let `D_(i_0) = 1` and `D_(i+1) = D_i (1 - 1/m_i - σ_(i+1))`.

**Lemma 2.** *Let `i >= i_0`, and let `V`, `V'` be tiles of size `v'_i` that are pure of different types. Then*

    d(V, V')  >=  D_i  -  sum over i_0 < j <= i of ( f_j(V) + f_j(V') ).

*Proof.* For `i = i_0` the tiles are single points with different colours, so `d = 1`. Let the claim be true for `i`, and let `j = i + 1`. Let `V` be pure of type `k` and `V'` pure of type `k'`, both of size `v_j`; let `k < k'`. Then `k < m_j`. Put `u = u_(j,k)`. Cut `V` into tiles `Q_a` of size `u`, and `Q_a` into tiles `q_(a,b)` of size `v'_i`, in the order of the positions. Cut `V'` in the same way into `Q'_a` and `q'_(a,b)`. Then `d(V, V')` is the mean of all `d(q_(a,b), q'_(a,b))`.

`Z_j` is a union of tiles whose sizes are multiples of `v'_i`. So each `q_(a,b)` is contained in `Z_j` or disjoint from it. Call `(a,b)` *good* if `q_(a,b)` and `q'_(a,b)` are disjoint from `Z_j`. The fraction of all `(a,b)` that are not good is at most `f_j(V) + f_j(V')`. Let `(a,b)` be good. Then `Q_a` and `Q'_a` are not among the tiles that make up `Z_j`. So:

- by 2, `ℓ_i` has a single value `l'` on `Q'_a`, since `ℓ_j = k' > k` there;
- by 3, at most the fraction `1/m_i + σ_j` of the points of `Q_a` has `ℓ_i = l'`;
- by 1, `q_(a,b)` is pure of some type `l`, and `q'_(a,b)` is pure of type `l'`. (For `i = i_0` tiles of size 1 are always pure.)

For fixed `a`, at most the fraction `1/m_i + σ_j` of all `b` is good with `l = l'`. For all other good `(a,b)` the claim for `i` gives a lower bound for `d(q_(a,b), q'_(a,b))`. For the remaining `(a,b)` we use `d >= 0`. Since the mean of `f_(j')(q_(a,b))` over all `(a,b)` is `f_(j')(V)`, we get

    d(V, V')  >=  D_i ( 1 - 1/m_i - σ_j - f_j(V) - f_j(V') )  -  sum over i_0 < j' <= i of ( f_(j')(V) + f_(j')(V') ).

As `D_i <= 1`, this is the claim for `i + 1`. ∎

## 6. The contradiction

Since `i_0 >= 4`, all `D_i` are at least `1 - sum over i >= i_0 of 2 · 2^(-i) >= 3/4`. Now choose `i_0` so large that also the sum of all `μ(Z_j)`, `j > i_0`, is at most `1/16`. This is possible by Lemma 1, since `A` does not depend on `i_0`.

Let `i > i_0`, and let `V`, `V'` be two independent random tiles of size `v_i`, each distributed as the tile that contains a random point. The mean of `f_j(V)` is `μ(Z_j)`. The probability that `V` is not pure is at most `μ(Z_(i+1))`. The probability that both are pure of the same type is at most `1/m_i`, since `V` is pure of type `k` with probability at most `μ(ℓ_i = k) = 1/m_i`. So by Lemma 2 the mean of `d(V, V')` is at least

    (3/4) ( 1 - 2/16 - 1/16 ) - 2/16  >  1/4,     for every i > i_0.                    (1)

On the other hand, the colour takes finitely many values, and the levels of the odometer generate. So for every `ε > 0` and all large sizes `v` there is a sequence `w` of colours with `μ{ x : colour of x != w(position of x in its tile of size v) } < ε`. Then the mean of `d(V, V')` for tiles of size `v` is at most `2ε`. For `ε = 1/8` and large `i` this contradicts (1). ∎
