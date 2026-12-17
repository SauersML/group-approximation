---
rg: 2
id: odometer-price-is-decided-by-names-proof
kind: route
title: "Tiles of the odometer give one common centre for the names; a common centre gives the tiles back, and no rate is lost"
target: odometer-price-is-decided-by-names
requires: []
---

## 0. Words and costs

`Φ` is the set of all concave nondecreasing `φ: [0,∞) -> [0,∞)` with `φ(0) = 0` and `φ(t)/t -> 0`. We use for `φ ∈ Φ`:

- (F1) `φ(s+t) <= φ(s) + φ(t)`; `φ(Ct) <= Cφ(t)` for `C >= 1`. So constants inside `φ` do not matter for integrability.
- (F2) `φ(t)/t` is nonincreasing. So `min(1, a/v) φ(v) <= φ(a)` for all `a >= 0, v > 0`.
- (F3) If `s_1 + ... + s_b <= s`, then `sum φ(s_i) <= b φ(s/b)`. The right side is nondecreasing in `b`.

Let `θ` be a bijection of `[0,n) = {0,...,n-1}`. A *break* of `θ` is an `i < n-1` with `θ(i+1) != θ(i) + 1`; its *jump* is `|θ(i+1) - θ(i)|`. Put

    cost(θ) = (1/n) ( sum over the breaks of θ of (1 + φ(jump))  +  the same for θ^(-1) ).

For words `w, w'` of length `n` let `d_φ(w, w')` be the minimum over `θ` of `cost(θ) + (1/n) #{ i : w_i != w'_θ(i) }`.
In words: `w` is cut into pieces, the pieces are put together in another order, every cut costs `1` plus `φ` of the distance, on both sides.

For a finite partition ("colour") `c` of `X` let `c_n(x)` be the word `c(x) c(Tx) ... c(T^(n-1)x)`.

**Definition.** `T` is *φ-loosely Kronecker* (φ-LK) if for every finite `c` and every `ε > 0` there are infinitely many `n` with a word `w` of length `n` such that `d_φ(c_n(x), w) < ε` for all `x` outside a set of measure `ε`.

There is ONE word `w`, a common centre. "Most pairs `c_n(x), c_n(x')` are close" is a different condition: `d_φ` does not satisfy the triangle inequality.

**Theorem A.** *Let `φ ∈ Φ`, let `T` be ergodic on a space without atoms, and let `S` be any odometer. Then `T` and `S` are φ-integrably orbit equivalent if and only if `T` is φ-LK.*

**Corollary.** φ-integrable orbit equivalence to one odometer implies it for all odometers.

**Lemma 1.** *If `T` is φ-LK, then for every `c` and `ε` there is such a word `w` for ALL large `n`.*

*Proof.* Take `m` and a word `v` of length `m` for `ε'`, with exceptional set `E`, and `(1 + φ(2m))/m <= ε'` (possible, since there are infinitely many `m`). Let `n` be large and `w` the beginning of `v^∞` of length `n`, `q = ⌊n/m⌋ - 1`. For `x` and `0 <= r < m` define `θ`: the piece `r + km + [0,m)` goes to `km + [0,m)`, `k < q`, by the best bijection for `T^(r+km)x` if this point is not in `E`, else by a shift; `[0,r)` and `[r+qm, n)` go by shifts to the rest `[qm, n)`. Between the pieces there are at most `n/m` breaks with jumps `<= 2m`, for `θ` and `θ^(-1)`: together at most `2(1+φ(2m))/m <= 2ε'`. The rest gives at most `2m/n + 10(1+φ(n))/n`, which tends to 0. The mean over `r` of the share of pieces that start in `E` is at most `(1/(n-2m)) #{i < n : T^i x ∈ E}`, with integral `<= 2ε'`. So for the best `r = r(x)` the value `d_φ(c_n(x), w)` has integral at most `7ε'` for large `n`. ∎

## 1. Orbit equivalent => φ-LK

`T` and `S` have the same orbits on `X`, `Tx = S^(α(x)) x`, `Sx = T^(β(x)) x`, and `φ(|α|), φ(|β|)` are integrable. Let `M(δ)` be the supremum of `∫_E (1 + φ(|α|) + φ(|β|)) dμ` over all `E` with `μ(E) <= δ`. Then `M(δ) -> 0` for `δ -> 0`. Fix a colour `c`. "Small" means: as small as we like, if `v`, then `u`, then `n` are chosen large enough.

**1.1 Tiles and intervals.** By (F2) the functions `min(1, |α|/v) (1 + φ(|α|) + φ(2v))` are at most `1 + 3φ(|α|)`, and they tend to 0 for `v -> ∞`. So their integral is small. Fix `v`, also with `(1 + φ(v))/v` small.

Let `u` be a size of the odometer. The space is divided into tiles `V` of size `u`, and each `y ∈ V` has a position `p(y) ∈ [0,u)`. Cut `[0,u)` at all numbers congruent to `o` modulo `v`, with an offset `o ∈ [0,v)`. This gives intervals `J` of length at most `v`. For `y ∈ V` let `J(y)` be the set of the points of `V` in the same interval as `y`. Let

    L = { y : Ty not in J(y) },        B = { y : p(y) is the last position of its interval }.

Two positions at distance `a` are separated for at most the share `min(1, a/v)` of all `o`; and `μ(Ty not in V) <= μ(|α| > √u) + 2/√u + 2/u -> 0` for `u -> ∞`. The share of `o` for which `p(y)` is a last position is `1/v`, except for `p(y) = u - 1`. So for the mean over `o`, hence for some `o` that we fix (depending on `u`), the two numbers

    λ = ∫_L (1 + φ(|α|) + φ(2v)) dμ,        λ' = ∫_B (1 + φ(|β|) + 2φ(v)) dμ

are small. In particular `μ(L)` is small.

**1.2 The usual value.** For large `u` there are functions `α'` and `c'` on `[0,u)` such that `y` is *right*, that is `α(y) = α'(p(y))` and `c(y) = c'(p(y))`, for all `y` outside a set of measure `δ`, with `δ -> 0` for `u -> ∞` (the levels of the odometer generate). The other points are *wrong*. We choose `u` after `v`, so also `v M(vδ)` is small.

Draw an arrow from `p` to `q = p + α'(p)` if a tile is wrong at `p` with probability `< 1/2` and if `q` lies in the same interval `J` as `p`.

- *No two arrows end in the same `q`.* If `p, p'` have arrows to `q`, some tile is right at `p` and at `p'`, and then `Ty = Ty'` for two different points.
- *There are at most `δu` cycles.* In a tile that is right on a whole cycle a point would be periodic. So each tile is wrong somewhere on each cycle; the cycles are disjoint, and the mean number of wrong positions is `δu`.

Remove one arrow from each cycle. Now the arrows form disjoint *paths*, each inside one interval `J`, which cover `[0,u)`. Let `K` be the number of paths, that is, of positions without an arrow. Such a position is wrong with probability `>= 1/2` (at most `2δu` positions), or it lost its arrow (at most `δu`), or `p + α'(p)` is not in its interval; in the last case at least half of the tiles have a point of `L` there. So `K <= (3δ + 2μ(L)) u`, and `K/u` is small.

**1.3 Joining the paths cheaply.** In an interval `J` with `K_J` paths, consider the pairs `(p, p+1)`, both in `J`, as edges between paths. They connect everything. So we can choose `K_J - 1` of them, the *bridges*, such that the arrows and bridges in `J` form a tree on the set `J`. Go once around this tree, using every edge twice. Order the paths of `J` by the time at which this walk first meets their starting points. This order of the paths, with each path run through from start to end, is a new order of `J`. Do this in all `J`. We get a bijection `ρ` of `[0,u)` with

    ρ(J) = J for every interval J,    and    ρ(p + α'(p)) = ρ(p) + 1 if p has an arrow.            (1)

**1.4 The cost of `ρ^(-1)`.** Let `V` be a tile, `d_V(p,q)` the distance along the orbit of `T` between the points of `V` with positions `p` and `q`; also for `q` in the next tile `S^u V`. Let `I(V)` be the sum of `1 + φ(d_V(p,q))` over all pairs `p, q` that are consecutive in the new order, except the pairs with an arrow at which `V` is right; the pair (last point of `V`, first point of `S^u V`) in the new order is included. We show that the mean of `I(V)/u` is small.

Call an interval *touched* if `V` is wrong somewhere in it. The points in touched intervals have measure `<= vδ`. In every interval `d_V(p,q) <= sum over r ∈ J of |β(r)|`, where `β(r)` is the value of `β` at the point with position `r`, `r` not the last in `J`.

- *Pairs in touched intervals.* There are at most `v` pairs in each. Together their mean is at most `v u M(vδ)`.
- *Pairs in the other intervals.* The `K_J - 1` pairs without an arrow lead from the end of a path to the start of the next one. We can go back along the path to its start, then along the walk around the tree. Arrows have length 1 in `V`, bridges have length `|β(p)|`. In total every arrow is used at most 3 times and every bridge at most 2 times. By (F1) and (F3) the sum of `φ(d_V)` is at most `K φ(5u/K) + 2 sum over the bridges of φ(|β|)`. The bridges have positions in a set of measure `<= K/u`. So the mean is at most `K + K φ(5u/K) + 2 u M(K/u)`, and this is small compared to `u`, since `K/u` is small.
- *From one interval `J` to the next one `J'`* (possibly in `S^u V`). We go inside the tree of `J` to the last position of `J`, by `β` to the first position of `J'`, and inside the tree of `J'` to the first point in the new order. So `φ(d_V) <= 2φ(v) + φ(|β(last of J)|)` + the values `φ(|β|)` at the bridges of `J` and `J'`; for a touched interval take all `φ(|β(r)|)`, `r ∈ J`, instead. The mean of the sum is at most `u λ' + 2u M(K/u) + 2u M(vδ)`.

**1.5 The cost of `ρ`.** Let `y` have position `p`. If `y` is right and `p` has an arrow, `ρ(p(Ty)) = ρ(p(y)) + 1`. If not, and `Ty ∈ J(y)`, then `y` is wrong or `p` is one of at most `3δu` positions, and the difference is at most `v`. If `y ∈ L`, then by `ρ(J) = J` the difference of the new positions, counted along the orbit of `S` through all tiles, is at most `|α(y)| + 2v`. So `1 + φ(difference)`, integrated over all `y` that do not have difference 1, is at most `4δ(1 + φ(v)) + λ`: small.

**1.6 From tiles to names.** Now `u` is fixed and `n -> ∞`. Let `w` be the beginning of length `n` of `(c'∘ρ^(-1))^∞`. Let `I = {x, Tx, ..., T^(n-1)x}`, and let `V_1, ..., V_g` be the tiles contained in `I`, in the order of `S`. Define `θ: I -> [0,n)` by `θ(y) = (a-1)u + ρ(p(y))` for `y ∈ V_a`; the other points of `I` go to `[gu, n)` in any order.

Let `D(y)` be the diameter, along `T`, of `V(y) ∪ S^u V(y)`, and `Y` the set of `y ∈ I` for which this set is not contained in `I`. Then `φ(D)` is at most the sum of `φ(|β|)` over `2u` points, so `∫ φ(D) <= 2u ∫ φ(|β|) < ∞`. If `T^i x ∈ Y`, then `D(T^i x) >= min(i+1, n-i)`. So the mean of `|Y|` over `x` is at most `2 ∫ min(D, n) dμ`, and

    (1 + φ(n))/n · mean|Y|  ->  0     for n -> ∞,                                            (2)

since `min(D,n) φ(n)/n <= φ(D)` by (F2), and it tends to 0 pointwise. So we can neglect all breaks at which a point of `Y` takes part. This includes the points outside the `V_a`, and also the passage from `V_a` to `V_(a+1)` if `V_(a+1) != S^u V_a`. The other breaks of `θ^(-1)` cost at most `sum of I(V_a)`; the mean over `x` of `(1/n) sum I(V_a)` is at most the mean of `I(V)/u`. The other breaks of `θ` are covered by 1.5, since leaving out tiles makes differences of positions smaller. The colours differ at wrong points and at points outside the `V_a` only. So the integral of `d_φ(c_n(x), w)` over `x` is small for all large `n`. Hence `T` is φ-LK. ∎

## 2. φ-LK => orbit equivalent

Let `S` be an odometer with sizes `h_1 | h_2 | ...`. We build an `S'` with the orbits of `T` which is isomorphic to `S`. Let `c_1, c_2, ...` be finite partitions, each finer than the one before, which together generate.

**2.1 Stages.** At stage `j` we have a size `n_j` of `S`, a set `B_j` such that the `T^i B_j`, `0 <= i < n_j`, are disjoint, and for the *tiles* `{x, Tx, ..., T^(n_j - 1) x}`, `x ∈ B_j`, a numbering `p_j` of their points by `0, ..., n_j - 1` (measurable in `x`). Let `X_j` be the union of the tiles, `ρ_j = μ(X \ X_j)`. Stage 0: `n_0 = 1`, `B_0 = X`, `p_0 = 0`.

*From `j` to `j+1`.* Write `n = n_j`. Let `c^+(y)` consist of `c_(j+1)(y)` and, for `y ∈ X_j`, of the place `t ∈ [0,n)` of `y` in its tile along `T` and of `p_j(y)`; for `y` outside `X_j` there is a sign `*` instead. Let `ε` be small, depending on `n`. By Lemma 1 there are a size `N = n_(j+1)`, a multiple of `n`, as large as we like, and a word `w` of length `N` such that `d_φ(c^+_N(x), w) < ε` for `x` outside a set `E`, `μ(E) < ε`. By Rokhlin's lemma there is a set `B` with disjoint `T^i B`, `0 <= i < N`, which cover all but `ρ_(j+1)` of the space, where `ρ_(j+1)` is as small as we like, depending on `N`. Replacing `B` by some `T^i B` we may assume `μ(B ∩ E) <= 2ε μ(B)`. This is `B_(j+1)`. For `x ∈ B \ E` let `θ_x` be a best bijection between `c^+_N(x)` and `w`, for `x ∈ B ∩ E` let `θ_x` be the identity.

*A second order on `[0,N)`.* A *`w`-tile* is an interval `Q ⊂ [0,N)` of length `n` whose letters contain `t = 0, 1, ..., n-1` in this order and values `π(0), ..., π(n-1)` that form a permutation of `[0,n)`. Two different `w`-tiles are disjoint. The rest `C` of `[0,N)` has a number of points divisible by `n`; divide `C`, from left to right, into *groups* of `n` points. Now `[0,N)` is divided into `N/n` *boxes*: `w`-tiles and groups. Order the boxes by their first elements, and let `σ` be the bijection of `[0,N)` that sends the `k`-th box (`k = 0, 1, ...`) onto `[kn, kn+n)`: a `w`-tile by `kn + π(t)`, a group in its increasing order. Define

    p_(j+1)(T^i x) = σ(θ_x(i)),     x ∈ B_(j+1),  0 <= i < N.

*Good tiles.* A tile of stage `j` is *good* if it is contained in a tile of stage `j+1` with `x ∈ B \ E`, and if `θ_x` has no break and no wrong colour on it. Then `θ_x` maps it onto a `w`-tile, the `k`-th box, say, and

    p_(j+1) = kn + p_j     on every good tile.                                                 (3)

Let `Z_(j+1)` be the set of all points outside the good tiles, `κ` its measure. Each break and each wrong colour spoils at most `n` points. So `κ <= ρ_(j+1) + ρ_j + 2n/N + nε + 2ε`. *We may assume that `κ` is as small as we like, depending on `n = n_j`*: choose `ρ_j` small after `n_j`, then `ε`, `N`, `ρ_(j+1)`. The mean over `x ∈ B \ E` of the number of bad points in its tile is at most `2κN`, and all points of `C` are images of bad points. So `|C| <= 2κN`.

**2.2 The groups are cheap.** For `i ∈ C` let `s(i)` be the length of the smallest interval that contains the group of `i`; for `i` in a `w`-tile let `s(i) = 0`. The groups lie in disjoint intervals. So by (F3)

    Σ := (1/N) sum over i ∈ C of φ(s(i))  <=  (|C|/N) φ( nN/|C| )  <=  2κ φ( n/(2κ) ),          (4)

and this is as small as we like, depending on `n`, since `φ(t)/t -> 0`.

**2.3 The first cocycle.** Let `A` be the set of all `y` such that `y` and `Ty` are in the same tile of stage `j+1`, but not in the same good tile. For `y ∈ A` put `α_(j+1)(y) = p_(j+1)(Ty) - p_(j+1)(y)`. Then `y` or `Ty` is in `Z_(j+1)`, or `y` is the last point of a tile of stage `j`. So `μ(A) <= 2κ + 1/n`. For all `i, i' ∈ [0,N)`

    |σ(i) - σ(i')|  <=  2|i - i'| + 2s(i) + 2s(i') + 6n.                                       (5)

Indeed, the first elements `m, m'` of the boxes of `i, i'` have distance at most `|i-i'| + s(i) + s(i') + 2n`. First elements of `w`-tiles have mutual distances at least `n`, and so have those of groups. So at most `2(|m-m'|/n + 1)` boxes begin in the interval from `m` to `m'`. By (5)

    ∫_A φ(|α_(j+1)|) dμ  <=  (2κ + 1/n)( φ(6n) + 2φ(1) ) + 2ε + 4Σ.

Here `2ε` bounds the breaks of the `θ_x`, and `4Σ` the terms `2φ(s)`, since each `i ∈ C` occurs at most twice.

**2.4 The second cocycle.** Let `k < N - 1`, let `y, z` be the points of a tile of stage `j+1` with `p_(j+1)(y) = k`, `p_(j+1)(z) = k+1`, and suppose that they are not in the same good tile. Let `A'` be the set of these `y`, and `|β_(j+1)(y)|` the distance of `y` and `z` along `T`. Put `i = σ^(-1)(k)`, `i' = σ^(-1)(k+1)`. Going from `i` to `i'` in single steps, we see by (F1) that

    φ(|β_(j+1)(y)|)  <=  φ(|i - i'|) + sum of φ(jump) over the breaks of θ_x^(-1) between i and i'.

There are three kinds of `k`. *(s1)* `i, i'` are in different boxes, which are then neighbours in the order of the boxes. *(s2)* They are in the same group. *(s3)* They are in the same `w`-tile `Q`, which is not the image of a good tile; then all points of `Q` are images of bad points.

*Sum of `φ(|i-i'|)`.* For (s2) at most `NΣ`. For (s3) at most `φ(n)` times the number of bad points. For (s1), `|i - i'| <= (m' - m) + 2n + s(i) + s(i')` with the first elements `m < m'` of the two boxes; the sum of all `m' - m` is at most `N`, and there are `N/n` boxes. So by (F3) at most `(N/n)φ(n) + 2(N/n)φ(n) + 2NΣ`, since `n >= 1` points of a group carry its `φ(s)`.

*How often is a break counted?* For (s2) at most once, for (s3) at most `n` times. For (s1), the part between `i` and `i'` is contained in `[m, m' + n)` together with the intervals of the at most two groups among the boxes. A given place is in at most 3 of the `[m, m'+n)` and in the interval of at most one group, which takes part in at most two steps. So at most 5 times.

Together, integrated over the tiles,

    ∫_(A') φ(|β_(j+1)|) dμ  <=  3φ(n)/n + 3Σ + κφ(n) + (n + 6)ε.

*Choice.* Choose the `n_j`, `j >= 1`, with `n_j >= 2^j` and `φ(6n_j)/n_j <= 2^(-j)`, and then the other numbers so small that for each `j >= 1` the sum of the two integrals is at most `10 · 2^(-j)`, and `sum of κ_j < ∞`. For `j = 0` the integrals are finite.

**2.5 The limit.** By Borel-Cantelli, for almost every `y` and all large `j`: `y` and `Ty` are in a common good tile of stage `j`, and `p_j(y) != n_j - 1`. (The exceptions have measure at most `2κ_j + 1/n_j` and `ρ_j + 1/n_j`.) Fix such a `j_0(y)`. If `V` is the good tile of stage `j` that contains `y`, `j >= j_0(y)`, then `V` is contained in the good tile of stage `j+1` that contains `y`, and so on. By (3) the differences `p_i(z) - p_i(y)`, `z ∈ V`, are the same for all `i >= j`. So

- `S'y`, the point `z` of the tile with `p_j(z) = p_j(y) + 1`, does not depend on `j >= j_0(y)`; `S'` is a bijection up to null sets, it moves points along the orbits of `T`, so it preserves the measure;
- `Ty = S'^(a) y` with `a = p_j(Ty) - p_j(y)`. So `S'` has the same orbits as `T`;
- this `a` is `α_(j+1)(y)` for the last `j+1` with `y ∈ A_(j+1)`. Such a last stage exists, since at stage 0 all tiles are single points. So `∫ φ(|α|) <= sum over j of ∫_(A_(j+1)) φ(|α_(j+1)|) < ∞`. The other cocycle: for almost every `y` there is a first stage from which on `y` and `S'y` are always in one tile, with successive numbers. By (3) they were not in one good tile at the stage before. So `y` is in `A'` at this stage, and `|β_(j+1)(y)|` is `|β(y)|`. So `∫ φ(|β|) < ∞`.

By (3), `P_j(y) = p_i(y) mod n_j` is the same for all large `i`. The map `P = (P_1, P_2, ...)` into the inverse limit of the `Z/n_j` satisfies `P(S'y) = P(y) + 1`. It is injective up to null sets: up to a set of measure `3ε_j + ρ_(j+1)`, the colour `c_(j+1)(y)` is the first component of the letter of `w` at the place `σ^(-1)(p_(j+1)(y))`, so it is a function of `p_(j+1)(y)`, and `p_(j+1)(y) = P_(j+1)(y)` up to a set of measure `sum over i > j of κ_i`. So every set that is measurable for some `c_j` is measurable for `P`. Hence `S'` is isomorphic to the translation by 1 on the inverse limit of the `Z/n_j`. Since the `n_j` are a subsequence of the sizes of `S`, this is `S`. ∎

## 3. First consequences

**Rank one.** *Every transformation of rank one is φ-LK for every `φ ∈ Φ`.* (With an odometer on one side this is a special case of the theorem of Correia and Petrakos, arXiv:2609.24820, for any two transformations of rank one.) Given `c` and `ε`, there are arbitrarily long words `W`, of length `h`, such that most of almost every orbit is covered by disjoint pieces with names close to `W`. Let `g` be about `(h/φ(h))^(1/2)`, `n = gh`, `w = W^g`. For most `x` the pieces that lie in `[0,n)` cover all but `ε + 2/g` of it. Send the `a`-th one to the `a`-th copy of `W`, and the rest to the rest, in order. There are at most `4g + 4` breaks, with jumps `<= gh`. They cost at most about `10g(1 + φ(gh))/(gh) <= 10/h + 10gφ(h)/h`, and this tends to 0.

**Entropy.** *If `log(1+t) <= Aφ(t) + A` and `T` is φ-LK, then `T` has entropy 0.* Given `w`, how many words `w'` of length `n` have `d_φ(w', w) < ε`? A bijection `θ` is determined by `θ(0)`, the places of its at most `εn` breaks, and the signed jumps `d` there, for which `sum log(1+|d|) <= 2Aεn`. The number of sequences of `b` integers with this property is at most `e^(4Aεn) (sum over d ∈ Z of (1+|d|)^(-2))^b`. Then there are at most `εn` wrong letters. So the number is at most `e^(o(1) n)` for `ε -> 0`, uniformly in `w`. So names of measure `1 - ε` have growth rate `o(1)`, and the entropy is 0. (This is the case "one side is an odometer" of the theorem of Kerr and Li.)
