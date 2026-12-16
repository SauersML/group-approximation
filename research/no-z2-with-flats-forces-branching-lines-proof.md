---
rg: 2
id: no-z2-with-flats-forces-branching-lines-proof
kind: route
title: Take limits of two flats that share large discs; let the centralizer act on the parallel set
target: no-z2-with-flats-forces-branching-lines
requires: []
---

`Gamma` acts on `X~` freely, properly and cocompactly by deck transformations, and `X~` is a locally finite CAT(0) complex of dimension 2. A flat plane is a subcomplex, because its intersection with an open 2-cell is open and closed in that cell. Intersections of flats are convex subcomplexes.

**Part 1.**

*Step 1. If flats share only small discs, they are periodic.* Suppose there is an `R` such that no two different flats share a disc of radius `R`. Let `F` be a flat. For a vertex `v` of `F` let `P(v)` be the union of the closed cells of `F` that meet the disc of radius `R` about `v`.
There are only finitely many pairs `(v, P(v))` up to `Gamma`. If `g` maps `(v, P(v))` to `(v', P(v'))`, then the flats `gF` and `F` share a disc of radius `R`, so `gF = F`. Hence the stabilizer of `F` has finitely many orbits on the vertices of `F`.
It acts properly and cocompactly on a Euclidean plane, so it contains `Z^2`, against the assumption.

*Step 2. Otherwise a half-plane is shared.* So for every `n` there are flats `F_n != F_n'` whose intersection `C_n` contains a disc of radius `n`. Since `C_n` is closed, convex and not all of `F_n`, the largest concentric disc `D_n` inside `C_n` exists and touches the boundary of `C_n` in `F_n` at a point `p_n`.
Move `p_n` into a fixed compact set by an element of `Gamma`, and pass to a subsequence such that `p_n -> p` and on each ball about `p` the subcomplexes `F_n` and `F_n'` are eventually constant. The limits `F` and `F'` are flats, and on each ball `C = F cap F'` is eventually equal to `C_n`.
The discs `D_n` have radius at least `n` and boundary point `p_n`, so `C` contains an open half-plane `H` of `F` with `p` on its boundary, after passing to a further subsequence. Also `p` lies on the boundary of `C` in `F`, since near `p` the subcomplex `C_n` is constant and its boundary is closed.
A closed convex subset of a plane that contains `H` is a half-plane parallel to `H` or the whole plane. As `p` is on both boundaries, `C` is the closure `H_0` of `H`. Its boundary `l` lies in the 1-skeleton, because `C` is a subcomplex.

*Step 3. The third flat.* Write `F = H_0 cup H_1` and `F' = H_0 cup H_2` with half-planes bounded by `l`. Then `H_1 cap H_2` lies in `F cap F' = H_0`, hence in `H_0 cap H_1 = l`. So `H_1 cup H_2` is a plane glued from two half-planes. It is locally isometrically embedded: at a point of `l` the two half-planes give two arcs of length `pi`
in the link that meet only in their ends, so together an embedded closed path of length `2 pi`. Links are CAT(1) graphs, so they have no closed path of length less than `2 pi`, and this one is isometrically embedded. Off `l` there is nothing to check. A local isometry from a plane to a CAT(0) space is an isometric embedding
(Bridson--Haefliger, II.4.14), so `H_1 cup H_2` is flat.

**Part 2.** The union of the lines parallel to `l` is a closed convex set that splits as `l x T` with `T` convex and CAT(0) (Bridson--Haefliger, II.2.14). It lies in a 2-complex, so `T` has dimension at most 1 and is an `R`-tree. The lines `l` and `gl` are parallel, so `g` preserves this set and its splitting.
By assumption `g` acts trivially on the factor `l`, so `g = (id, h)`. Since `Gamma` acts freely on a CAT(0) space it is torsion-free, and no power `g^k` with `k != 0` has a fixed point; so `h` has no fixed point in `T`. An isometry of a complete `R`-tree without fixed point is a translation along an axis `A`. Hence the set `Min(g)` of points moved least by `g` contains the flat `l x A` (Bridson--Haefliger, II.6.2(4)).

Now `Min(g) = Y x R` with `g` acting as a translation of `R` and `Y` closed, convex, CAT(0). Here `Y` contains a copy of `l` and has dimension at most 1, so it is an unbounded tree. The centralizer `C(g)` acts cocompactly on `Min(g)` (K. Ruane, *Dynamics of the action of a CAT(0) group on the boundary*, Geom. Dedicata 84 (2001), Theorem 3.2),
so `C(g)/<g>` acts properly and cocompactly on `Y`. It is therefore infinite and virtually free, and contains an element of infinite order, the image of some `d` in `C(g)`. Then `<g, d>` is abelian, torsion-free, and `d^k` is in `<g>` only for `k = 0`, so it is `Z^2`.

*The remark after the theorem.* If two different parallels `l_1`, `l_2` of `l` in the 1-skeleton lie over the same edge path of `X` such that nearest points lie over the same point, the deck transformation that takes one vertex of `l_1` to its nearest point on `l_2` takes `l_1` to `l_2` pointwise in this way, and part 2 applies.
