---
rg: 2
id: thin-tiles-lock-infinite-folding-patterns
kind: claim
title: An infinite pattern of rigid tiles can be locked although every finite piece of it folds
---
**Every finite piece folds, the whole does not.** There is a tiling of the whole plane by rhombi with side 1 with this property: if the tiles are rigid and have hinges at the common edges, then every finite piece with more than one tile folds in ordinary space without touching itself. The whole tiling does not fold at all, in any dimension, even if the tiles may pass through each other. The more rows a piece has on both sides of the middle row, the less it folds.

![Pieces with 3, 7 and 17 rows, each folded as far as it goes, and the locked pattern](artifacts/op-rings/finite-pieces-fold-the-whole-does-not.svg)

*Three pieces of this tiling, each folded as far as its zigzag can go, and a part of the whole tiling, which stays flat. The orange row is the middle row. The farther a row is from it, the thinner is every second tile of this row.*

**Why.** Opposite sides of a tile stay parallel however the pattern is folded, so every row and every column carries one arrow of length 1, a point on a sphere. Take the arrows of two neighbouring columns, which are `90°` apart in the flat tiling, and the arrow of a row. The angles from the row's arrow to the two others are angles of tiles, so they never change: they are `90° + t` and `t` for a row whose thin tiles have the angle `t`. In the flat tiling the three arrows lie on one great circle, the columns' arrows at the angle `90°`. In a folded piece they are the corners of a spherical triangle, and the triangle inequality says that the columns' arrows are at least `90°` and at most `90° + 2t` apart. Finitely many rows have a smallest `t > 0`, so there is some room, and every row's arrow can be put above the plane of the two others. With infinitely many rows and `t → 0` there is no room: the two arrows stay `90°` apart, every row's arrow stays in their plane, and nothing moves. This holds on the spheres of all dimensions.

For finite grids of parallelograms in space the full list of those that can move is known: Nawratil (arXiv 2609.39517v1), with a theorem of Kovalev and Orevkov (arXiv 2212.11231). This page is about infinite patterns and about all dimensions.

**Setting.** All tiles are convex, centrally symmetric polygons that meet edge to edge, for example parallelograms or regular hexagons. Tilings where a corner of one tile lies inside an edge of another one are excluded. A *folding* into `R^n` is a continuous map from the pattern to `R^n` that keeps all distances inside every tile. So the tiles are rigid, the hinges are the common edges, and tiles may pass through each other. For grids and periodic tilings this last freedom does not change which patterns fold in `R^n` for `n >= 3`: by part 3 of Theorem 1, what folds at all also folds without meeting itself. The folding is *flat* if it keeps the distances in the whole pattern, so flat means unfolded here. A pattern *folds* in `R^n` if it has a folding into `R^n` that is not flat; otherwise it is *locked* in `R^n`.

A *grid* is a pattern of parallelograms in rows and columns, finite or infinite. The sides of its tiles are positive multiples of unit vectors `a_i`, one for each row `i`, and `b_j`, one for each column `j`: the tile in row `i` and column `j` has the sides `a_i` and `b_j`, up to length. The angle `α_ij` from `a_i` to `b_j` lies strictly between `0` and `π`. If all `b_j` are parallel, the rows are straight bands, and the grid folds along the straight lines between them, if there are at least two rows; the same holds for the `a_i` and the columns. So for grids assume from now on that neither all `a_i` nor all `b_j` are parallel.

**Theorem 1 (grids).**

1. *Dimension at least four.* The grid folds in `R^n`, for every `n >= 4`, exactly if its tiles do not get arbitrarily thin: there is an `ε > 0` with `ε <= α_ij <= π - ε` for all `i, j`.
2. *Dimension three.* The grid folds in `R^3` exactly if its tiles do not get arbitrarily thin **and** the rows or the columns have only two directions.
3. *No meeting.* If the grid folds in `R^n`, `n >= 3`, then it can also be moved out of the flat position continuously in `R^n` such that at no time two different points of it are at the same place.

So every finite grid folds in four dimensions, and an infinite grid with arbitrarily thin tiles is locked in every dimension.

**The example.** All sides have length 1, the columns have the directions `45°` and `-45°` in turns, and row `i` has the direction `-(45° + 45°/(1+|i|))`, for all integers `i`. The thin tiles of row `i` have the angle `45°/(1+|i|)`, so the whole is locked in every dimension. A piece is a set of finitely many neighbouring rows and columns, with at least two tiles. For `m >= 1` the zigzag of the columns in the piece with the rows `-m, ..., m` (and at least two columns) can get steeper by `45°/(1+m)` and not more: the angle between the arrows of two neighbouring columns can grow from `90°` to `90° + 90°/(1+m)`, in every dimension from three on.

**Theorem 2 (where the folding stops, dimension three).** Let the columns have the directions `±γ` with `0 < γ < π/2`, both occurring, and let row `i` have the direction `-θ_i`, so `γ < θ_i < π - γ`. Let `δ_i` be the smaller one of `θ_i` and `π - θ_i`. A folding sends the unit vectors `a_i`, `b_j` along the sides to unit vectors `a'_i`, `b'_j`. The foldings that keep all `b'_j` in one plane through `0` are given, up to motions of space, by one angle `γ'` and one sign `σ_i = ±1` for every row:

`b'_j = (cos γ', ±sin γ', 0)`, `a'_i = (cos θ_i cos γ / cos γ', -sin θ_i sin γ / sin γ', σ_i h_i)`, where

`h_i² = (1 - sin²γ / sin²γ') (1 - cos²θ_i / cos²γ')`, `γ <= γ' <= inf δ_i`, `γ' < π/2`.

The signs are free. So the zigzag can only get steeper, and it stops at `γ' = inf δ_i`. If a row reaches this infimum, then this row is completely closed: two neighbouring tiles of it from columns of different directions lie in one plane on the same side of their common edge. In an infinite grid the infimum need not be reached; then no row is completely closed at the stop. If all `σ_i = 1` and `γ < γ' < inf δ_i`, the folded pattern does not meet itself.

![A grid with six row directions, flat, half folded, and at the point where the orange row is closed](artifacts/op-rings/folding-grid-three-stages.svg)

*Another grid in three stages. The columns have the directions `±35°`. The orange row has the angle `50°`, the nearest to the zigzag. When the zigzag has gone from `35°` to `50°`, the orange row is closed, and the zigzag cannot get steeper. Here neighbouring rows tilt to opposite sides, as in Miura's pattern, and near the end tiles may pass through each other.*

The best-known relative of this family is Miura's pattern for folding maps and solar panels: all rows have the direction `θ_i = 90°`, and the signs `σ_i` change from row to row. There all rows are parallel, so it is not among the grids of the two theorems, but the formula gives its folding too, and nothing stops it before the zigzag is closed, `γ' → 90°`.

**Theorem 3 (periodic tilings).** Take a tiling of the whole plane as in the setting that repeats in two independent directions. If it is not a grid of parallelograms, it is locked in every dimension. If it is a grid, it folds in `R^n` for every `n >= 4`, and in `R^3` exactly if the rows or the columns have at most two directions.

The same proof works without periodicity whenever the strips of tiles fall into at least three nonempty classes such that strips of different classes always cross. This is so for the tilings that de Bruijn's method makes from at least three families of parallel lines, among them the Penrose tilings that come from a regular pentagrid. They are locked in every dimension.

**The general reason, in plain words.** Each strip of tiles carries one arrow, and folding means turning these arrows while the angles between crossing strips stay the same. Three strips that cross each other keep their arrows in one plane, so they are stiff. In a grid, one 2 x 2 matrix fixes the shadow of every arrow on one plane and how far the arrow sticks out of this plane, no matter how large the grid is. In space only the side on which it sticks out is still free. Every tile limits this matrix, and infinitely many tiles that get thinner and thinner leave it no room at all.

**What is known, and what we found here.**

| Statement | Source |
|---|---|
| Folding grids of parallelograms is the same as moving two sets of points on the sphere; full list of the finite grids in space that can move, also of those without a flat state | Nawratil, arXiv 2609.39517v1 (30 September 2026), with a theorem of Kovalev and Orevkov, arXiv 2212.11231 |
| Folding surfaces of translation with a zigzag of two slopes, and those over two plane curves in perpendicular planes (translational T-hedra; T-hedra go back to Sauer and Graf, 1931) | known, see Section 1.1 of Nawratil's paper (classes `N_0` and `N_1`) |
| Miura's pattern | Miura, *Method of packaging and deployment of large membranes in space*, 1985 |
| Strips of tiles as a tool for parallelogram tilings; for infinitesimal motions in the plane (Power) | de Bruijn; Power, arXiv 2107.06602 |
| Pressing an infinite pattern flat, layer on layer: if every finite part allows it, then so does the whole (for patterns whose creases do not crowd together, stated exactly there) | Eppstein, arXiv 2410.07666v1, Lemma 17 |
| The locked pattern with folding pieces, infinite grids, dimension four and higher, periodic tilings, one proof with one matrix | [[thin-tiles-lock-infinite-folding-patterns-proof]] |

Eppstein's lemma is a contrast: for pressing flat the finite parts decide about the whole, for folding rigid tiles at all they do not. The reason is that pressing flat closes every crease completely, while our pieces fold less and less when rows are added, and in the limit nothing is left.

For finite grids in `R^3` part 2 of Theorem 1 is close to known results. The formula of Theorem 2 may be known as well: limits of folding for a related class of surfaces (T-surfaces) are treated by Izmestiev, Rasoulzadeh and Tervooren, arXiv 2302.08925, which we have not read in full. Nawratil notes that his construction also gives infinite nets in space that move, without a condition on thin tiles. For the exact condition for infinite grids, the locked pattern, the dimensions from four on and Theorem 3 we found no earlier answer (eleven web searches on 2026-12-16, read as excerpts; Nawratil's paper was read in full by the referee, its proofs not checked).

**What stays open.** Infinite tilings that are not periodic and not grids: which of them fold, in terms of the crossings of their strips. Infinite polyhedral surfaces with holes, for example those made of squares with six at every corner: there the arrows must also add up to zero around every hole.
