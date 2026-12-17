---
rg: 2
id: exact-euler-characteristic-of-merging-regions-proof
kind: route
title: "Add over the cells: the regions around one cell follow Kingman's coalescent, and a merger changes the sum by minus the Euler characteristic of the contact"
target: exact-euler-characteristic-of-merging-regions
requires: []
---

Notation and parts (a) to (c) as in `exact-euler-characteristic-of-merging-regions`. Let `N` be the number of tiles.

**(a)** The Euler characteristic of a closed union of cells is the sum of `(-1)^{dim}` over its open cells. An open cell `σ` lies in the region `A` if and only if one of the tiles around `σ` belongs to `A`. So `σ` lies in as many regions as there are different regions among the `k` tiles around it. These `k` tiles are pairwise adjacent. So at each time the different regions among them are pairwise adjacent, and each two of them merge at rate 1, whatever happens elsewhere. Their number is therefore the number of blocks of Kingman's coalescent started from `k` blocks: it goes from `m` to `m-1` at rate `m(m-1)/2`. We add the means over all cells.

The mean `κ_k(t)` is known (S. Tavaré 1984). Here is a short proof. Let `u_i(k) = k(k-1)···(k-i+1)/(k(k+1)···(k+i-1))`. Then `u_i(k-1)/u_i(k) = (k-i)(k+i-1)/(k(k-1)) = 1 - i(i-1)/(k(k-1))` for `k > i`, and `u_i(k) = 0` for `k < i`. So `(k(k-1)/2)(u_i(k-1) - u_i(k)) = -(i(i-1)/2) u_i(k)` for all `k`. Hence `Σ_i (2i-1) u_i(k) e^{-i(i-1)t/2}` satisfies the equation for `κ_k(t)`. At `t = 0` it is `k`: with `a_i = (k+i-1)u_i(k)` we have `(2i-1)u_i(k) = a_i - a_{i+1}`, and `a_1 - a_{k+1} = k`.

For the contacts: if `A` and `B` merge, the sum of the Euler characteristics changes by `χ(A ∪ B) - χ(A) - χ(B) = -χ(A ∩ B)`. Every adjacent pair merges at rate 1, and there are finitely many states. So `N (E X)'` is minus the mean of the sum of `χ(A ∩ B)` over the adjacent pairs. ∎

**(b)** We have `κ_1 = 1`, `κ_2 = 1 + e^{-t}`, `κ_3 = 1 + (3/2)e^{-t} + (1/2)e^{-3t}` and `κ_4 = 1 + (9/5)e^{-t} + e^{-3t} + (1/5)e^{-6t}`. The Euler characteristic of the torus is 0, so `Σ (-1)^{d+1-k} f_k = 0`, and `f_1 = 1`.

* `d = 1`: this gives `f_2 = 1`.
* `d = 2`: each of the three tiles at a vertex is an embedded disc and has one corner there, so three edges meet at each vertex. Each edge has two ends, so `f_2 = 3f_3/2`, and `f_2 = 3`, `f_3 = 2`.
* `d = 3`: the four tiles at a vertex divide a small sphere around it into four discs. Three of them meet at each corner, so with `v` corners and `e` edges `3v = 2e` and `v - e + 4 = 2`, that is, `v = 4` and `e = 6`. So four edges meet at each vertex of the pattern, `f_3 = 2q`, and `f_2 = q + 1`.

Inserting this gives the formulas for `E X`.

*Black regions.* A cell with `m` regions around it lies in the black part with probability `1 - (1-p)^m`. This is `p`, `p + p(1-p)` and `p + p(1-p)(2-p)` for `m = 1, 2, 3`. An edge has `m = 2` with probability `e^{-t}`. A vertex has `m = 3` with probability `e^{-3t}` and `m = 2` with probability `(3/2)(e^{-t} - e^{-3t})`. So the mean per tile is

`p(1-3+2) + p(1-p) ( -3e^{-t} + 3(e^{-t} - e^{-3t}) + 2(2-p)e^{-3t} ) = p(1-p)(1-2p) e^{-3t}`. ∎

**(c)** *The contact is a surface.* A cell lies in `A ∩ B` if and only if a tile of `A` and a tile of `B` are around it. These two tiles share a face with this cell in its closure. So `A ∩ B` is the union of the closed faces between `A` and `B`. We look at a point of it.

* Inside a face, `A ∩ B` is a disc near the point.
* At an edge with no third region, one of the three tiles is alone, and two of the three faces at the edge belong to `A ∩ B`: a disc. At an edge with three regions one of the three faces belongs to `A ∩ B`: a half disc, and the edge is on the boundary.
* At a vertex, the four discs on a small sphere have 4 corners and 6 edges, and by assumption any two of them share an edge. So any two share exactly one edge, as in a tetrahedron. If only `A` and `B` are there, the tiles are divided as 1 + 3 or 2 + 2, and the border between the two groups is one circle, of three or four edges. So `A ∩ B` is a disc near the vertex. If there are further regions, `A` and `B` have there one tile each, or two and one. Then their common border on the sphere is one edge, or two edges with a common corner, that is, one arc. So `A ∩ B` is a half disc near the vertex, and the vertex is on the boundary.

So `A ∩ B` is a compact surface, and its boundary consists of closed curves along edges with three different regions. It is orientable, because `A` lies on one side and `B` on the other, and the torus is orientable.

*Euler characteristics.* By (a) the sum over all contact surfaces has the mean `-(E X)' = (1 - q/5)e^{-t} + (6q/5)e^{-6t}` per tile.

*Genera.* A connected orientable surface of genus `g` with `b` boundary curves has Euler characteristic `2 - 2g - b`. So the sum of all `2g` is at least minus the sum of the Euler characteristics minus the number of all boundary curves. Each boundary curve contains an edge with three different regions, and each such edge belongs to the boundary of exactly three contact surfaces, once each. An edge has three different regions with probability `e^{-3t}`. So there are on average at most `3 · 2q e^{-3t}` boundary curves per tile. This gives the bound.

*Faces.* A face lies between different regions with probability `e^{-t}`, and there are `f_2 = q + 1` faces per tile. ∎
