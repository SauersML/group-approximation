---
rg: 2
id: finite-holes-never-unlock-an-endless-floor-proof
kind: route
title: Whole corners lock, so only a chain of holes can cut, and cut strips are still endless
target: finite-holes-never-unlock-an-endless-floor
requires: [thin-tiles-lock-infinite-folding-patterns]
artifacts: [research/artifacts/op-rings/holes-in-the-endless-floor.svg, research/artifacts/op-rings/holes_in_the_floor_picture.py, research/artifacts/op-rings/holes_in_the_floor_check.py]
---
A tile is *there* if it is not missing. "Flat together" is always meant in one given folding into some `R^n`. We use two simple facts.

**(a)** The map of a tile is determined by its values on two of its edges that do not lie on one line, because the tile has a distance-keeping map and the two edges span the plane. So if a tile has common edges with two tiles that are flat together, and these two edges do not lie on one line, then the three tiles are flat together. Two different edges of a hexagon never lie on one line.

**(b)** Two sets of tiles that are flat together, and that have a tile in common, are flat together as one set.

## 1. Whole corners

**Lemma 1.** If the three hexagons around a corner are all there, they are flat together.

*Proof.* Let `v_1, v_2, v_3` be the images of the unit vectors along the three edges at this corner. Any two of them are sides of one tile, so their angle is `120°` and `<v_i, v_j> = -1/2`. So `|v_1 + v_2 + v_3|² = 3 - 6/2 = 0`, and the three vectors lie in one plane, at `120°` to each other, as in the honeycomb. There is a distance-keeping map of the plane that sends the corner and the three edges to their images, and it gives the map of each of the three tiles. ∎

Call two tiles that are there *equivalent* if one gets from one to the other by steps, where each step goes from a tile to another tile at a common corner whose three tiles are all there. The classes are called *clusters*. By Lemma 1 and (b) the tiles of a cluster are flat together.

## 2. Chains: part 1 of Theorem 1

**Lemma 2.** If `S` and `T` are there and belong to different clusters, then there is a chain of missing tiles, closed or endless in both directions, such that a path from the centre of `S` to the centre of `T` (in general position) crosses its line an odd number of times. Here a link that the chain runs through several times counts several times.

*Proof.* Let `A` be the cluster of `S`, and `|A|` the union of its tiles. Look at the edges between a tile of `A` and a tile not in `A`. At a corner that belongs to `0, 1, 2, 3` tiles of `A` there are `0, 2, 2, 0` such edges. So these edges form curves without double points that do not meet each other, closed or endless in both directions, and an endless one leaves every bounded region at both ends.

A path from the centre of `S` to the centre of `T` leaves `|A|` for the last time through an edge of one of these curves, `g` say. The curve `g` divides the plane into two sides. The tiles of `A` hang together along edges between tiles of `A`, so they are all on one side. After its last exit the path does not meet `|A|`, so it does not meet `g`, and it starts on the other side. So `S` and `T` lie on different sides of `g`.

Let `e_i` be the edges of `g` in order, and `b_i` the tile at `e_i` that is not in `A`. Let `v` be the corner between `e_i` and `e_{i+1}`.

- If two tiles at `v` belong to `A`, then `b_i = b_{i+1}`, and this tile is missing: otherwise all three tiles at `v` would be there, and `b_i` would belong to `A`.
- If one tile at `v` belongs to `A`, then `b_i` and `b_{i+1}` are neighbours, and at least one of them is missing, for the same reason.

So if `b_i` is there, then both ends of `e_i` are of the second kind, and `b_{i-1}` and `b_{i+1}` are missing. They are the third tiles at the two ends of the edge `e_i`, so they are linked. Go through the `b_i` in order and write down the missing ones, without repeating the same tile several times in a row. Each one is linked to the next. If `g` is closed we get a closed chain. (It could consist of one tile only if `g` went around this tile alone; but `T` is on that side of `g`, and `T` is there.) If `g` is endless, we get an endless chain that leaves every bounded region at both ends, because each tile has only six edges.

It remains to compare the line `c` of the chain with `g`. A maximal part of `g` on the border of one missing tile `b`, from a corner `v` to a corner `v'` of `b`, may be replaced by the two segments from `v` to the centre of `b` and from there to `v'`. If the next missing tile `b'` is a neighbour of `b`, the new curve goes from the centre of `b` over a common corner to the centre of `b'`, and we may replace this by the straight segment. If a tile `b_i` that is there lies between them, the new curve goes from the centre of `b` along `e_i` to the centre of `b'`, and this is already a straight segment, since the centre of the third tile at an end of `e_i` lies on the line of `e_i`. So `c` arises from `g` by changes inside missing tiles only, each of them of bounded size. No centre of a tile that is there is passed. So a path between two such centres crosses `c` an odd number of times exactly if this holds for `g`. ∎

Two tiles that are not flat together are in different clusters, so Lemma 2 gives a chain. If some path between their centres did not meet its line, the path would have a positive distance from it. Then a small change would bring the path into general position, still without meeting the line. That would be `0` crossings, and `0` is not odd. This proves part 1 of Theorem 1.

## 3. The hull: part 2

The centres of the tiles of a chain lie in `K`, so its line lies in `K`. Let `S` and `T` be tiles that are there with centres outside `K`. If the complement of `K` is connected, there is a path between these centres that does not meet `K`, and by part 1 the two tiles are flat together.

The complement of a closed convex set `K` in the plane is connected unless `K` is a line or a strip between two parallel lines. Indeed, let `x` and `y` be outside `K`. Each of them lies in an open half plane that does not meet `K`. If these two half planes meet, we can go from `x` to `y` in their union. If not, their edges are parallel and `K` lies between them. If `K` contains a line, it is a line or a strip. If it contains no line, it is bounded in at least one of the two directions between the parallels, and we can go around this end.

If finitely many tiles are missing, `K` is bounded. If all missing tiles lie in a wedge with an angle below `180°`, then `K` lies in this wedge, and it contains no line. ∎

## 4. The dotted line: part 3

Let `l` be the horizontal axis. Take half the height of a hexagon, `√3/2`, as unit of height. The centres of the tiles that are cut by `l` have height `0`, and all other centres have a whole number as height. Going along `l` we meet in turns an edge of length `1` and a tile of width `2`, so the centres on `l` have the distance `3` from one to the next.

*Each half floor is one cluster.* Let `a` and `b` be the centres of two neighbouring tiles with positive heights. They have two common neighbours, with centres `c` and `c'`, and `c + c' = a + b`. So one of `c`, `c'` has a positive height as well, and `a`, `b` and this one are the three tiles around a corner, all of them there. Any two tiles above `l` are connected by steps between neighbours above `l`. So the tiles above `l` form one cluster or a part of one, and the same holds below `l`.

*All tiles on `l` are missing.* Let a folding be given. The upper half floor is flat together, with a map `f` of the plane, and so is the lower one, with a map `f'`. They have the edges on `l` in common, so `f = f'` on `l`. In `R^3` this means that `f'` is `f` followed by a turn about the line `f(l)`. Conversely, every turn gives a folding: all common edges of the two half floors are on `l`.

*One tile `M` on `l` is there.* The left corner of `M` lies on `l`, and the edge that begins there lies on `l`. The other two tiles at this corner are the upper and the lower neighbour of this edge. All three are there. So `M` and both half floors are in one cluster. This holds for every tile on `l` that is there. ∎

## 5. Nothing is cheaper: part 4

Let `S` and `T` be not flat together, and suppose that no closed chain separates them. By Lemma 2 there is an endless chain `(b_j)`, `j` a whole number, and a path `P` from centre to centre that crosses its line an odd number of times. Choose `N` such that `P` meets no link between `b_j` and `b_{j+1}` with `j >= N` or `j < -N`.

Suppose `b_i = b_j` for some `i < -N` and `j > N`. Then `b_i, ..., b_j` is a closed chain. It contains all links that `P` meets, so `P` crosses it an odd number of times. So every path between the two centres meets its line, because for a closed line the number of crossings of a path in general position is odd or even depending on its end points only. This contradicts the assumption. So the two ends of the chain, `j > N` and `j < -N`, have no tile in common.

Let a point be given. Each of the two ends begins at some distance from this point, at most `d` say, and goes to infinity in steps of length at most `3`. So for every whole `k >= 1` it has a tile whose centre has a distance in `(d + 3(k-1), d + 3k]` from the point. These are at least `(r - d)/3 - 1` different tiles within the distance `r`, for each of the two ends. So `2(r-d)/3 - 2` is a lower bound, and `C = 2d/3 + 2` will do. It depends on the point, because `d` does. On a line, points with the distance `3` from one to the next that lie in a disk of radius `r` are at most `2r/3 + 1` many. ∎

## 6. Five: part 5

Let `F` be a finite set of missing tiles, and let a folding be given. By part 2 all tiles outside a bounded region are flat together. Let `O` be the set of all tiles that are flat together with them, and `Z` the set of all other tiles that are there. `Z` is finite. By (a) every tile of `Z` has at most one neighbour in `O`. Suppose that `Z` is not empty.

Arrange the tiles in rows, each tile with a left and a right neighbour in its row, two neighbours in the row above and two in the row below. Let `h` be the number of rows that contain tiles of `Z`, let `k` be the number of tiles of `Z` in the highest and `m` in the lowest of these rows.

*One row, `h = 1`.* The `k` tiles of `Z` have at least `k + 1` neighbours in the row above, at least `k + 1` in the row below, and one to the left of the first and one to the right of the last tile. None of them is in `Z`, and at most `k` of them are in `O`. So at least `2k + 4 - k = k + 4` tiles are missing.

*At least two rows.* We list neighbours of `Z` outside `Z`: at least `k + 1` above the highest row, at least `m + 1` below the lowest row, and in each of the `h` rows one to the left of the first and one to the right of the last tile of `Z`. These are at least `k + m + 2 + 2h` tiles. Each of them is a neighbour of a tile of the highest row, of the lowest row, or of the first or last tile of `Z` in another row. These are at most `k + m + 2(h - 2)` tiles of `Z`, and each has at most one neighbour in `O`. So at least `6` tiles are missing.

So at most four missing tiles leave everything flat together. If exactly five are missing and `Z` is not empty, then `h = k = 1`: one tile with five missing neighbours. And in this case the tile can turn about its last common edge. ∎

## 7. Proof of Theorem 2

We use the following facts from Sections 1 and 6 of [[thin-tiles-lock-infinite-folding-patterns-proof]]. The tiling is divided into *strips*, each of them endless in both directions, and every tile belongs to at least two strips. All edges of a strip `s` are translates of each other, and `e(s)` is a unit vector along them. Every strip has a *slope*. There are finitely many slopes, because up to translations that keep the tiling there are finitely many edges, and so finitely many strips. There are at least three, because the tiling is not a grid. Two strips with the same slope have no tile in common, two strips with different slopes have exactly one, their *crossing*. Every strip `s` is kept by a translation `λ(s) ≠ 0` that keeps the tiling.

In a folding of the tiles that are there, two opposite edges of a tile have images with the same direction. So all edges of one *uninterrupted part* of a strip, a sequence of tiles of `s` one after the other that are all there, carry the same unit vector `u`. If such parts of two strips `s` and `t` have a tile in common, the product of their two vectors is `<e(s), e(t)>`.

**Three slopes.** *Let `Q` be a set of uninterrupted parts of strips, of at least three slopes, such that any two of them with different slopes have a tile in common. Then there is a linear map `L` from the plane to `R^n` that keeps lengths, with `u = L e` for all parts in `Q`.* This is the argument "Three slopes" in Section 6 of that page; it uses only the products just named.

**One tile.** Let `T` be missing. Finitely many strips go through `T`; call the others *whole*. Let `s` be any strip and `r` a strip of another slope. The strips `r + kλ(s)`, for all whole numbers `k`, have the slope of `r`, and their crossings with `s` are the translates of one tile by `kλ(s)`. So they are different strips, and `s` is crossed by infinitely many whole strips of every other slope in each of its two directions. In particular there are whole strips of every slope, and two of them with different slopes cross in a tile that is there. So there is an `L` as above for all whole strips.

Let `s` be a strip through `T`. The tile `T` divides it into two endless parts. Each of them is crossed by whole strips `r` and `t` of two other slopes. The product of its vector `u` with `L e(r)` and `L e(t)` is `<e(s), e(r)>` and `<e(s), e(t)>`. So the projection of `u` to the image of `L` is `L e(s)`, which already has length `1`, and `u = L e(s)`.

So the linear part of the map of every tile is `L`. The plane without `T` and without all corners is connected, so all tiles hang together along edges, and the maps of neighbours agree on their common edge. So all maps are one map of the plane. ∎

**Many tiles.** Choose `d > 0` such that every open disk `B(x, d)` of radius `d` meets, for each of the slopes, a tile of a strip of this slope. This is possible because all translates of a tile by the translations of the tiling come near every point. For a point `x` let `Q(x)` be the set of all strips that have a tile meeting `B(x, d)`. It is finite. For each `s` in `Q(x)` take the shortest sequence of tiles of `s`, one after the other, that contains all tiles of `s` meeting `B(x, d)` and the crossings of `s` with all strips of `Q(x)` of other slopes. All these tiles together are finitely many. They depend only on the set of tiles that meet `B(x, d)`, and up to translations of the tiling there are only finitely many such sets. So there is an `R > d` such that for every `x` all these tiles lie within the distance `R` of `x` with at least one point.

Let `x` be a point whose distance from every missing tile is larger than `R`. Then all these tiles are there, and the sequences are uninterrupted parts of at least three slopes, any two of different slopes with a tile in common. So `u = L e` for all of them with one `L`, and `L` is the linear part of the map of every tile that meets `B(x, d)`. These tiles hang together along edges, because the disk without the corners in it is connected. So they are flat together.

The set `Y` of all these points `x` is open. In a connected piece of `Y` we can go from every point to every other one in steps shorter than `d`. If `|x - x'| < d`, the disks `B(x, d)` and `B(x', d)` overlap in an open set, so some tile meets both, and by (b) the tiles that meet one of the two disks are flat together. ∎

*The three examples.* If finitely many tiles are missing, `Y` contains everything outside a large disk. If all missing tiles lie in a wedge `W` with an angle below `180°`, the points with distance at most `R` from `W` form a closed convex set that contains no line, so its complement is connected (Section 3), and `Y` contains it. If the missing tiles are single tiles whose distances from each other are all larger than `2R + 1`, then the points with distance at most `R` from them form disjoint bounded convex sets, at a distance of at least `1` from each other, and one can go around each of them. So `Y` is connected.

**A line.** Let `l` be a line that contains an edge, and let all tiles be missing whose inner part meets `l`. Every other tile lies on one side of `l`, and common edges of tiles on different sides are on `l`. So the turn of one side about `l` gives a folding. The two tiles at the given edge on `l` are both there, because `l` contains a side of each of them and they are convex. So the folding is not flat. ∎

**Two tests in the honeycomb.** *Two half lines.* Let `h` be a half of `l`, and `m` a half line that begins at the same point, contains no edge and makes an angle strictly between `0` and `180°` with `h`. Let all tiles be missing whose inner part meets `h` or `m`. The inner part of every other tile lies in one of the two sectors between `h` and `m`. A common edge of two tiles in different sectors lies in `h` or in `m`, so it lies in `h`. So the turn of the smaller sector about `l` gives a folding. It is not flat: far out on `h` there is an edge whose two neighbours are not cut by `m`, so they are there, and they lie in different sectors. The centres of the missing tiles have at most the distance `1` from the smaller sector, so `K` contains no line, and by part 2 of Theorem 1 all tiles with centres outside `K` are flat together.

*A line `m` that contains no edge.* Let all tiles be missing whose inner part meets `m`. A common edge of tiles on different sides would lie in `m`, so there is none. Each side is one cluster: let the height be the distance from `m` on this side. A tile is there exactly if the height of its centre is at least a certain number `w`, the same for all tiles. If `a` and `b` are centres of neighbours that are there, then the centres of their two common neighbours have together the same height as `a` and `b`, so one of them is there, too, and the three tiles are around one corner. Two tiles that are there are connected by steps between neighbours that are there: two of the six steps, at `60°` to each other, do not lead down, and from the two tiles one can reach a common tile by such steps. ∎

## 8. A test

The script `research/artifacts/op-rings/holes_in_the_floor_check.py` (Python, no other packages) is a check and not a part of the proof. It names tiles by whole numbers and uses clusters, and it also joins two flat pieces that have two common edges on different lines.

- 150 random floors with holes in a disk of 91 tiles: of 20494 tiles that are there, 1331 do not belong to the main cluster. A closed chain of missing tiles separates exactly these 1331 from the main cluster, as in Lemma 2.
- Up to motions of the honeycomb there are 8, 45 and 313 sets of three, four and five missing tiles that hang together by links. In 1, 6 and 58 of them a closed chain encloses a tile that is there. None of the sets of three or four loosens anything, also not the ring of three with any fourth tile near it. Exactly one of the sets of five loosens something: the five neighbours of one tile.

These numbers agree with part 5. Parts 2, 3 and 4 and Theorem 2 are not tested.

The picture was drawn by `research/artifacts/op-rings/holes_in_the_floor_picture.py`.
