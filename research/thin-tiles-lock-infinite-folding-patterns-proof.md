---
rg: 2
id: thin-tiles-lock-infinite-folding-patterns-proof
kind: route
title: Every strip carries one arrow, and one matrix controls a folded grid
target: thin-tiles-lock-infinite-folding-patterns
requires: []
artifacts: [research/artifacts/op-rings/finite-pieces-fold-the-whole-does-not.svg, research/artifacts/op-rings/folding-grid-three-stages.svg, research/artifacts/op-rings/folding-grid.html, research/artifacts/op-rings/folding_grids_picture.py, research/artifacts/op-rings/folding_grids_check.py]
---
## 1. Arrows on strips

The pattern is a tiling of the plane (locally finite, as usual) or a grid. In both cases the region that it covers is simply connected, and every point of this region has a neighbourhood that meets only finitely many tiles. For a grid this is seen as follows. Continue it by one more row and column on every side where it ends, with the same directions as the last ones. The tiles still do not overlap, because no positive combination of the `a_i` is a positive or negative combination of the `b_j`. The angles around every inner corner add up to `2π`. So every point of the old region is an inner point of a union of finitely many tiles. (A bounded part of the plane can still meet infinitely many tiles of a grid, for example if row `i` has the height `2^{-i}`; they come close only to points outside the region.)

Call two edges related if they are opposite sides of one tile, and let a *strip* be a class of the equivalence relation that this generates. All edges of a strip `s` are translates of each other. Choose a direction on them, and let `e(s)` be the unit vector in this direction. Two strips *cross* if some tile has sides from both. Then `e(s)` and `e(t)` are not parallel, because a convex polygon has at most two sides in one direction.

**Lemma 1.** Up to translations, foldings into `R^n` are the same as maps `u` from the strips to the unit vectors of `R^n` with

(1) `<u(s), u(t)> = <e(s), e(t)>` whenever `s` and `t` cross.

The folding is flat exactly if there is a linear map `L: R² → R^n` that keeps lengths, with `u(s) = L e(s)` for all `s`.

*Proof.* A folding `F` keeps distances on a tile, so there it is an affine map that keeps lengths. So it sends opposite sides to parallel sides of the same direction, and there is one unit vector `u(s)` for all edges of `s`. On a tile that has sides from `s` and `t`, inner products are kept. This gives (1).

Conversely, let `u` satisfy (1). For a tile `T`, the vectors `u(s)` have the same inner products as the vectors `e(s)`, where `s` runs through the strips of its sides, and these `e(s)` span `R²`. So there is a linear map that keeps lengths and sends `e(s)` to `u(s)` for these `s`. Now walk along edges and add up the images of the edges, `u(s)` times the length. Around a tile every side occurs once in each direction, so the sum is `0`. As the region is simply connected, the sum along a path depends only on its end points. This gives the images of the vertices, and on every tile the map extends to an affine map that keeps lengths.

If `u = L e`, then `F` is `L` up to a translation, so it is flat. If `F` is flat, it is the restriction of an affine map that keeps lengths, and its linear part is `L`. ∎

## 2. One matrix for a grid

In a grid the strips are the rows and the columns, and every row crosses every column. We write `a_i`, `b_j` for the vectors `e` and `a'_i`, `b'_j` for the vectors `u`. So (1) says `<a'_i, b'_j> = <a_i, b_j>` for all `i, j`. Neither all `a_i` nor all `b_j` are parallel, so the `a_i` span `R²`, and so do the `b_j`.

**Lemma 2.** For every folding of the grid into `R^n` there are a plane `E` through `0` in `R^n`, an invertible linear map `L: R² → E`, and vectors `p_i`, `q_j` perpendicular to `E` with

(2) `b'_j = L b_j + q_j`, `a'_i = L^{-T} a_i + p_i`, `<p_i, q_j> = 0` for all `i, j`.

Here `L^{-T}` is the inverse of the transposed map `L^T: E → R²`. With the positive definite matrix `S = L^T L` this gives

(3) `|q_j|² = 1 - <S b_j, b_j> >= 0`, `|p_i|² = 1 - <S^{-1} a_i, a_i> >= 0`.

The folding is flat exactly if `S = 1`. Conversely, if a positive definite `S` satisfies the inequalities in (3), and if there are vectors `p_i`, `q_j` in `R^{n-2}` with the lengths in (3) and with `<p_i, q_j> = 0` for all `i, j`, then they come from a folding into `R^n`.

*Proof.* Let `W` be the span of all `b'_j`, let `W_0` be the space of all `w` in `W` that are perpendicular to every `a'_i`, and let `E` be the orthogonal complement of `W_0` in `W`. Write `b'_j = c_j + q_j` with `c_j` in `E` and `q_j` in `W_0`, and let `d_i` be the orthogonal projection of `a'_i` to `E`. Then `<d_i, c_j> = <a'_i, c_j> = <a'_i, b'_j> = <a_i, b_j>`.

The `c_j` span `E`, as the `b'_j` span `W`. The `d_i` span `E`: a vector of `E` perpendicular to all `d_i` is perpendicular to all `a'_i`, so it is in `W_0` and in `E`, and therefore `0`.

Put `L b_j = c_j`. This defines a linear map on `R²`: the `b_j` span `R²`, and if a finite sum `Σ λ_j b_j` is `0`, then `<d_i, Σ λ_j c_j> = <a_i, Σ λ_j b_j> = 0` for all `i`, so `Σ λ_j c_j = 0`. It is onto `E`. If `L x = 0`, then `<a_i, x> = <d_i, L x> = 0` for all `i`, so `x = 0`. So `L` is invertible and `E` is a plane. From `<L^T d_i, b_j> = <d_i, L b_j> = <a_i, b_j>` for all `j` we get `L^T d_i = a_i`.

The vector `p_i = a'_i - d_i` is perpendicular to `E`, and so is `q_j`. As `a'_i` and `d_i` are perpendicular to `q_j`, so is `p_i`. The lengths in (3) follow from `|a'_i| = |b'_j| = 1`.

If `S = 1`, then all `p_i` and `q_j` are `0` and `L` keeps lengths, so `L^{-T} = L` and the folding is flat by Lemma 1. If the folding is flat, `a'_i = L_0 a_i` and `b'_j = L_0 b_j` with a map `L_0` that keeps lengths. Let `P` be the orthogonal projection to `E`. By (2), `P L_0 b_j = L b_j` and `P L_0 a_i = L^{-T} a_i` for all `i, j`. So `L = P L_0 = L^{-T}`, and `S = L^T L = 1`. This uses only (2). So the sentence about flat foldings holds for every way to write a folding in the form (2), also for the one in the converse. When we speak of the `S`, `p_i` and `q_j` of a given folding, we mean those built here from `W` and `W_0`.

For the converse take `E = R² × 0`, let `L` be the positive square root of `S`, and define `a'_i`, `b'_j` by (2). ∎

## 3. Proof of Theorem 1, parts 1 and 2

**Thin tiles lock the grid.** Suppose that a folding into some `R^n` is given and that there is no `ε` as in the theorem. We show `S = 1`. There are tiles `(i_k, j_k)` whose angle tends to `0` or to `π`. After passing to a subsequence, `a_{i_k}` tends to a unit vector `x` and `b_{j_k}` to `x` or `-x`. By (3) `<S x, x> <= 1` and `<S^{-1} x, x> <= 1`. So

`1 = <S^{1/2} x, S^{-1/2} x> <= |S^{1/2} x| |S^{-1/2} x| <= 1`.

Equality in the Cauchy-Schwarz inequality, with both lengths equal to `1`, gives `S^{1/2} x = S^{-1/2} x`, that is, `S x = x`. Let `y` be a unit vector perpendicular to `x`; then `S y = m y` with some `m > 0`. Some `b_j` is not parallel to `x`. Write `b_j = ξx + ηy` with `η ≠ 0`; then `ξ² + mη² <= 1 = ξ² + η²`, so `m <= 1`. Some `a_i` is not parallel to `x`, and in the same way `1/m <= 1`. So `m = 1` and `S = 1`.

**Otherwise it folds in dimension four and higher.** Let `ε <= α_ij <= π - ε` for all `i, j`. We may write `a_i` and `b_j` as unit vectors with the arguments `φ_i` and `ψ_j` such that `ψ_j - φ_i = α_ij` as real numbers: fix one row, `0` say, and one column, `0` say, with arguments `φ_0` and `ψ_0 = φ_0 + α_00`, and choose `ψ_j` in `(φ_0, φ_0 + π)` and `φ_i` in `(ψ_0 - π, ψ_0)`. Then `ψ_j - φ_i` lies in `(φ_0 - ψ_0, φ_0 - ψ_0 + 2π)`, which is contained in `(-π, 2π)`, and it equals `α_ij` up to a multiple of `2π`. As `α_ij` is in `(0, π)`, the two are equal.

Hence `sup φ_i + ε <= inf ψ_j` and `sup ψ_j + ε <= inf φ_i + π`. Take the line with the argument `sup φ_i + ε/2` and the line with the argument `sup ψ_j + ε/2`. They are different, and they separate the directions of the `a_i` from those of the `b_j`, with the distance at least `ε/2` from all of them. There is a quadratic form `N` that vanishes exactly on these two lines. It changes sign at each of them, so after a choice of the sign there is a `c > 0` with `N(a_i) >= c` for all `i` and `N(b_j) <= -c` for all `j`.

Let `N` also denote the symmetric matrix of this form, and `S = 1 + tN` with `t > 0`. Then `<S b_j, b_j> <= 1 - tc`. And `S^{-1} = 1 - tN + O(t²)`, so `<S^{-1} a_i, a_i> <= 1 - tc + O(t²)`, where `O(t²)` does not depend on `i`. For small `t` the matrix `S` is positive definite and satisfies (3). In `R^{n-2}` with `n >= 4` there are two perpendicular unit vectors `f` and `g`. Take `p_i = |p_i| f` and `q_j = |q_j| g`. By Lemma 2 this gives a folding, and it is not flat, as `S ≠ 1`.

**Dimension three.** Now `R^{n-2}` is a line, and `<p_i, q_j> = 0` says that `p_i = 0` or `q_j = 0` for every pair. So all `p_i` are `0` or all `q_j` are `0`. If all `q_j` are `0`, the quadratic form of `S - 1` vanishes at all `b_j`; if all `p_i` are `0`, the one of `S^{-1} - 1` vanishes at all `a_i`. If the folding is not flat, both forms are not zero, and a quadratic form on `R²` that is not zero vanishes on at most two lines. So the columns or the rows have at most two directions, and exactly two, since they are not all parallel. By the first part the tiles do not get arbitrarily thin. For the converse we may exchange rows and columns (reflect the plane, so that the angles stay between `0` and `π`), and assume that the columns have two directions. Take the line that halves the angle between them as the first axis. Then we are in the situation of Theorem 2, and `δ_i >= γ + ε` for all `i`, so there is a `γ'` with `γ < γ' < inf δ_i`. ∎

## 4. Proof of Theorem 2

Every unit vector `b_j` is `(cos γ, ±sin γ)` or its negative; as the angles from a fixed `a_i` to all `b_j` lie in `(0, π)`, with the coordinates of the theorem no negatives occur, and `a_i = (cos θ_i, -sin θ_i)` with `γ < θ_i < π - γ`. So `|cos θ_i| < cos γ`.

A folding keeps all `b'_j` in one plane through `0` exactly if all `q_j` are `0`: if `q_j ≠ 0` for some `j`, the span `W` is larger than `E`. So we look for all `S` with `<S b_j, b_j> = 1` for all `j`. The two equations for the columns `±γ` say that `S` is diagonal with entries `s_1, s_2 > 0` and `s_1 cos²γ + s_2 sin²γ = 1`. So there is exactly one `γ'` in `(0, π/2)` with `s_1 = cos²γ'/cos²γ` and `s_2 = sin²γ'/sin²γ`. With `L = diag(√s_1, √s_2)` we get the printed formulas for `b'_j` and for the first two coordinates of `a'_i`. Put `A = sin²γ/sin²γ'` and `B = cos²θ_i/cos²γ'`. Then

`<S^{-1} a_i, a_i> = B cos²γ + A sin²θ_i = B - B sin²γ + A - A cos²θ_i = A + B - AB (sin²γ' + cos²γ') = A + B - AB`,

because `B sin²γ = AB sin²γ'` and `A cos²θ_i = AB cos²γ'`. So `h_i² = |p_i|² = (1 - A)(1 - B)`.

If `γ' < γ`, then `A > 1` and `B < cos²γ/cos²γ' < 1`, so the product is negative, which is impossible. For `γ' = γ` the folding is flat. If `γ' > γ`, then `A < 1`, and `h_i² >= 0` means `|cos θ_i| <= cos γ'`, that is, `γ' <= δ_i`. The sign of the third coordinate is free for each row, by the converse in Lemma 2.

*The stop.* If `γ' = δ_i > γ` and, say, `θ_i = δ_i`, then `a'_i = (cos γ, -sin γ, 0)`. The determinants of its first two coordinates with those of `(cos γ', ±sin γ')` are `sin(γ' + γ) > 0` and `-sin(γ' - γ) < 0`. In the flat pattern both have the same sign. So a column with the direction `+γ` and its neighbour with the direction `-γ` have their tiles in this row on the same side of the common edge, in one plane: they lie on each other. (Neighbouring columns with the same direction stay flat side by side.) The case `θ_i = π - δ_i` is a mirror image.

*No meeting.* Let all `σ_i = 1` and `γ < γ' < inf δ_i`. Then all `h_i > 0`, so the third coordinate grows strictly from row to row and is constant along the columns' edges. So it determines the row and the place in it. For a fixed place the points of the folded pattern form a translate of one zigzag line with the directions `(cos γ', ±sin γ')`, and its first coordinate grows strictly. So no two points of the pattern go to the same point. ∎

*Miura's pattern.* The converse in Lemma 2 does not use that the `a_i` span `R²`. So the formula also gives foldings if all `θ_i` are `90°`; then `h_i² = 1 - sin²γ/sin²γ'` for all `i`, and `γ'` can be any number with `γ <= γ' < π/2`.

## 5. Proof of Theorem 1, part 3, and the example

**Dimension three.** After an exchange of rows and columns we are in the situation of Theorem 2 with `γ < inf δ_i`. Choose `γ_1` with `γ < γ_1 < inf δ_i`, take all `σ_i = 1`, and let `γ'` run from `γ` to `γ_1`. The formulas are continuous in `γ'`. For `γ' = γ` the pattern is flat, and for `γ' > γ` it does not meet itself, by Section 4.

**Dimension at least four.** Take the foldings of Section 3 with `S = 1 + tN`, `L = S^{1/2}`, `p_i = |p_i| f` and `q_j = |q_j| g`, and let `t` run from `0` to a small `t_0`. All these vectors are continuous in `t`. For `t = 0` the pattern is flat. Let `0 < t <= t_0`. Then all `|p_i|` and all `|q_j|` are positive, by the estimates in Section 3. Fix one corner of the grid as the origin, there and in the image. Every point of the grid is a sum `P + Q` in exactly one way, where `P` is on the line of edges with the directions `a_i` and `Q` on the line of edges with the directions `b_j` through this corner. Its image is the sum of the images of `P` and `Q`. As `f`, `g` and `E` are perpendicular to each other, the component of the image along `f` depends only on `P` and grows strictly along the first line, and the component along `g` depends only on `Q` and grows strictly along the second one. So the image determines `P` and `Q`, and no two points go to the same point. ∎

A grid in which all rows or all columns are parallel, with at least two straight bands, can be bent a little along one of the straight lines between the bands, and then it does not meet itself either. So the sentence on the page of the theorem, that for `n >= 3` it does not matter whether tiles may pass through each other, holds for all grids. By Theorem 3 it holds for periodic tilings, because those that are not grids are locked in both senses.

**The example.** The rows and columns with side 1 cover the whole plane, without overlaps. The columns form a zigzag line `z`, the graph of a function with values in an interval of length `1/√2` and with slopes `±1`. Row `i` is the strip between a translate of `z` and its translate by `a_i = (cos θ_i, -sin θ_i)` with `θ_i = 45° + 45°/(1+|i|)`. As `θ_i` lies in `(45°, 90°]`, we have `sin θ_i > cos θ_i >= 0`, so each translate lies strictly below the one before. And the sum of the vertical parts `sin θ_i > 1/√2` over many rows grows without bound, in both directions, while `z` is bounded. So every point of the plane lies in some row, and a bounded region meets only finitely many rows.

The angle between `a_i` and the direction `-45°` is `45°/(1+|i|)`, and it tends to `0`. By part 1 of Theorem 1 (for `n >= 4`) and part 2 (for `n = 3`) the tiling is locked in `R^n` for all `n >= 3`; in the plane it is locked too, because the plane is contained in `R^3`.

Now take a piece with finitely many neighbouring rows and columns. If it has only one row or only one column, and at least two tiles, it can be bent along one common edge. If it has at least two rows and two columns, then not all its rows are parallel, since `θ_i ≠ θ_{i+1}`, both directions of columns occur, and `min δ_i > 45°`. So it folds in `R^3` without meeting itself by part 3. For the rows `-m, ..., m` with `m >= 1` and at least two columns, `min δ_i = 45° + 45°/(1+m)`, and by Theorem 2 the angle `2γ'` between the arrows of two neighbouring columns takes all values from `90°` to `2 min δ_i`. By the next paragraph it takes no others, in no folding and in no dimension. ∎

**A short way to see it.** This proof was found by the referee and checked by the author of this page. It uses neither Lemma 2 nor Theorem 1. Let the columns have the directions `±γ` and row `i` the direction `-θ_i`, as in Theorem 2. Take any folding into any `R^n`, and two columns `j` and `k` with the directions `γ` and `-γ`. The angle from `a'_i` to `b'_j` is `θ_i + γ`, and the angle from `a'_i` to `b'_k` is `θ_i - γ`. Let `ω` be the angle between `b'_j` and `b'_k`. By the triangle inequality on the sphere `2γ <= ω <= 2θ_i`, and `ω <= 2π - 2θ_i`, because the three angles add up to at most `2π`. So

`2γ <= ω <= 2 inf δ_i` in every folding, in every dimension.

If `inf δ_i = γ`, then `ω = 2γ`. Then equality holds for every row, so every `a'_i` lies in the plane of `b'_j` and `b'_k`, in the same position as in the flat pattern. The `a_i` are not all parallel, so the `a'_i` fix this plane, and it is the same for all `j` and `k`. So the folding is flat. ∎

## 6. Proof of Theorem 3

Let the tiling be invariant under a lattice `Λ` of translations. There are only finitely many tiles and edges up to `Λ`.

*Strips are long lines.* For a strip `s` let `n(s)` be the unit vector perpendicular to `e(s)`, to the left of it. Start at an edge of `s`, go through the tile on its left side to the opposite edge, and so on. In each step the edge moves by the sum of the sides of the tile between them, and this sum has a positive product with `n(s)`. There are finitely many different steps, so these products are bounded below by a positive number. So a strip passes through every tile at most once, and it is infinite in both directions. Join the midpoints of its edges through the centres of the tiles to a curve `g(s)`. It has no double points and goes to infinity on both sides.

Two of the edges of `s` differ by an element of `Λ`. So there is a `λ(s) ≠ 0` in `Λ` with `s + λ(s) = s`, and `g(s)` stays within a bounded distance of a line of direction `λ(s)`. By the *slope* of `s` we mean this direction.

*Crossings.* Two different curves `g(s)`, `g(t)` meet only in the centres of tiles that contain sides of both, and there they cross, because each passes from the middle of one side to the middle of the opposite side. If we go along `g(t)` in the direction of `n(t)`, we cross `g(s)` from its right side to its left side or the other way round, and which of the two happens depends only on the vectors `e(s)` and `e(t)`: the middles of the sides of a convex tile follow each other around the tile in the same order as the outer normals `±n(s)`, `±n(t)` of these sides. The curve `g(s)` divides the plane into two sides. A curve cannot cross twice in a row from the right side to the left side. So two strips cross at most once.

If `s` and `t` have the same slope, then a common multiple of `λ(s)` and `λ(t)` (or of `λ(s)` and `-λ(t)`) keeps both strips, so one crossing would give infinitely many. So they do not cross. If `s` and `t` have different slopes, `g(t)` goes from one side of `g(s)` to the other, because both stay near lines with different directions. So they cross exactly once.

In every tile at least two strips cross. So there are at least two slopes.

*Three slopes.* Let there be at least three slopes, and let a folding into `R^n` be given. Choose strips `r` and `s` of different slopes. They cross, so `e(r)`, `e(s)` are linearly independent, and by (1) there is a linear map `L: R² → R^n` that keeps lengths with `L e(r) = u(r)` and `L e(s) = u(s)`. Let `t` be a strip that crosses both. Then `u(t)` and `L e(t)` are unit vectors with the same products with `u(r)` and `u(s)`. So the orthogonal projection of `u(t)` to the image of `L` is `L e(t)`, which already has length `1`. Hence `u(t) = L e(t)`. This holds for all strips `t` whose slope is different from those of `r` and `s`. Fix one such `t`. Every strip with the slope of `r` crosses `s` and `t`, so the same argument with `s` and `t` in the place of `r` and `s` gives `u = L e` for it; the map is the same `L`, since `L e(s) = u(s)` and `L e(t) = u(t)`. In the same way for the strips with the slope of `s`. So `u = L e` for all strips, and the folding is flat by Lemma 1.

*Two slopes.* Strips of the same slope do not cross, so in every tile exactly two strips cross, and every tile is a parallelogram. The curves `g(s)` of one slope do not meet each other and are ordered like the integers, since only finitely many come near a bounded region and `Λ` moves them on in both directions. Every curve of the first slope crosses every curve of the second slope exactly once, along each curve the crossings follow each other in the order of the other family, and the tiles correspond to the crossings. Choose the directions `e` so that all curves of one family are run through in the same sense. Then the second curves all cross the first ones from the same side, so the angle from `e(r)` to `e(s)` is in `(0, π)` for all `r` of the first and `s` of the second slope, or for none, and then we exchange the two families. So the tiling is a grid. It has finitely many different angles, so Theorem 1 applies if neither all rows nor all columns are parallel. If all rows or all columns are parallel, the grid folds along parallel straight lines, and this family has one direction. ∎

*Without periodicity.* The part "Three slopes" uses only that the strips fall into at least three classes, none of them empty, such that strips of different classes always cross. In a tiling that is dual to several families of parallel lines (de Bruijn, *Algebraic theory of Penrose's non-periodic tilings of the plane*, 1981), the strips are the lines, a tile stands for the point where lines meet, and lines of different families always meet. ∎

## 7. A test

The script `research/artifacts/op-rings/folding_grids_check.py` (Python with numpy) is a check and not a part of the proof.

- Formula of Theorem 2: 2000 random grids with seven rows, largest error `7·10^-16`.
- Dimension four: 2000 random grids with six row and six column directions. All fold with the matrix `S = 1 + tN`, with errors below `2·10^-15`.
- Dimension three, three row and three column directions: from 300 random starts, 25 for each of 12 grids, a search for solutions of (1) found 300 solutions. All of them are flat, up to `2·10^-11`.

- The example: the pieces with the rows `-m, ..., m` for `m = 2, 8, 100` satisfy the formula at their stop, with errors below `10^-14`, and `0.001°` beyond the stop some `h_i²` is negative.

Theorem 3 is not tested. The two pictures on the page of the theorem were drawn with the formula of Theorem 2 by `research/artifacts/op-rings/folding_grids_picture.py`. The page `research/artifacts/op-rings/folding-grid.html` shows pieces of the same tiling in motion; it needs no other files and works in any browser.
