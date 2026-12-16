---
rg: 2
id: infinite-2-cycles-and-the-linear-tree-defect
kind: claim
title: "In an aspherical Cayley complex, how many 2-cells must be removed until no infinite surface is left? For square-summable 2-cycles exactly b_2^(2); for all infinite 2-cycles exactly the least number of 2-cells that break when edges are rerouted along chains; and nothing need be removed only for free groups"
distinct_from:
  tree-defect-counted-by-rank: that measures the damage of a chain rerouting by a rank and computes it from the cost; this counts the broken 2-cells of chain reroutings and shows that the count is a hitting number for infinite 2-cycles.
  broken-2-cells-at-least-second-l2-betti-number: that is the lower bound for reroutings by words; this puts a third number between the two sides of that bound.
  tree-defect-equals-second-l2-betti-in-dimension-two: that is the open question whether the two outer numbers agree; this splits it at a number with a picture.
---

**The picture.** Take the Cayley complex of a group: points, edges for the generators, a 2-cell for every relator at every point. An *infinite 2-cycle* gives a number to every 2-cell, perhaps to infinitely many, such that at every edge the numbers cancel. An example is an infinite surface in the complex. We want to remove 2-cells at random, by a rule that looks the same from every point of the group, until no infinite 2-cycle is left. How many must we remove per point?

**Definition.** Let `P = <S | R>` be a finite presentation of an infinite group `G`, and `Y` its Cayley complex, with one 2-cell for each pair of a relator and an element of `G`. Let `K` be a field. An infinite 2-cycle over `K` is a function `x` from the set of 2-cells to `K` with `dx = 0`; no condition at infinity. (Every edge lies on finitely many 2-cells, so `dx` makes sense.) Let `D` be a random set of 2-cells whose law is invariant under `G`. Its *density* is the sum over `r` in `R` of the probability that the 2-cell of `r` at `1` is in `D`. To meet `x` means to contain a 2-cell where `x` is not 0. Let `c_K(P)` be the infimum of the densities of all `D` with this property: almost surely, `D` meets all infinite 2-cycles over `K` other than 0 at the same time. (For one fixed `x` with infinitely many values that are not 0, independent random 2-cells of any small density are enough. The question is about all `x` at once.)

**Theorem.**
1. *Rerouting along chains.* `c_K(P)` is the infimum of the number of broken 2-cells per point over all chain reroutings with coefficients in `K` (`tree-defect-counted-by-rank`; the number is `n(h)` there, defined for `K = C` and aspherical `P`; the definition for every `K` and `P` is in the proof). It depends only on the characteristic of `K`.
2. *Square-summable cycles.* If `D` has to meet only the square-summable 2-cycles, the least density is the von Neumann dimension of the space of these cycles, and it is reached. So if the presentation complex is aspherical,

       b_2^(2)(G)  <=  c_K(P)  for K of characteristic 0,     and     c_K(P)  <=  td(P)  for every K.

3. *Nothing removed.* Let the presentation complex be aspherical. Then `Y` has an infinite 2-cycle over `K` other than 0 if and only if `G` is not free.
4. *How far one must look.* Let `P` be as in 3 and `G` not free. Suppose `D` stops all infinite 2-cycles within distance `L`: no 2-cell `v` outside `D` carries a function `x` with `x(v) = 1` that avoids `D` and has `dx = 0` at all edges at distance at most `L` from `v`. Then the density of `D` is at least `1/N(L)`, where `N(L)` is the largest number of 2-cells with an edge at distance at most `L` from one 2-cell.
5. *Surfaces.* For the usual presentation of the group of a closed orientable surface of genus at least 1, `c_K(P) = 0`. Let `B(n)` be the ball of radius `n` in `G`, let `L >= 2` and `b = |B(L-1)|`. Then there is a `D` of density at most `(1 + log b)/b` that stops all infinite 2-cycles within distance `L`. So the bound in 4 is sharp up to a factor of order `L`. For genus 1 it is sharp up to a constant factor: there density `1/|B((L-1)/2)|` is enough.
6. *Cohomology.* Let `P` be as in 3. Then `D` meets every infinite 2-cycle over `K` other than 0 if and only if its 2-cells span the vector space `H^2(G; KG)`. So `c_K(P)` is the least density of 2-cells that span `H^2(G; KG)`, and whether it is 0 depends only on `G` and the characteristic of `K`.

**Idea.** If `D` meets every infinite 2-cycle, then by compactness it stops them within a finite distance of each 2-cell. In finite linear algebra "there is no solution" means that there is a certificate, and the certificates, put together, are the chain rerouting. In statement 3 the certificates are the same at all points of the group, so they split the chain complex over `KG`, and the theorem of Stallings and Swan applies. For statement 2 take the determinantal process of the space of square-summable 2-cycles; Lyons proved that such a random set determines every element of the space.

**What it means.** The question whether `td = b_2^(2)` in dimension two (`tree-defect-equals-second-l2-betti-in-dimension-two`) is now two questions with a picture each.
- *Are all infinite 2-cycles as easy to meet as the square-summable ones?* This is `c_K(P) = b_2^(2)(G)`, for `K` of characteristic 0. It does the work of the first two of the three missing steps on `tree-defect-counted-by-rank` at once, the first one in its linear form.
- *Once all infinite 2-cycles are stopped, can the rest of the complex be pushed into a graph?* This is `td(P) = c_K(P)`, the third step. If nothing has to be removed, it is the theorem of Stallings and Swan.

Equality `b_2^(2) = c_K = td`, for `K` of characteristic 0, holds for all groups in the table of `tree-defect-equals-second-l2-betti-in-dimension-two` where it says yes.

**A limit, and where we stop.** The definition makes sense for every matrix `a` over `CG` in place of the boundary map: `D` has to meet all infinite solutions of `x a = 0`. Again the least density `c(a)` is at least `dim ker a`. But an automorphism `s` of the field `C` maps the infinite solutions for `a` to those for `s(a)`, so `c(s(a)) = c(a)`. So if `c(a) = dim ker a` were true for all matrices over `CG`, then the von Neumann dimensions of kernels would not change under automorphisms of `C`. This is known for sofic groups. In general it is open, already for torsion-free groups and automorphisms that fix the algebraic numbers (`vn-rank-galois-invariant-for-torsion-free-groups`). So a proof of the first question that works for all matrices would contain a statement on ranks that is open. The matrices here have integer coefficients, so this is a warning and not an obstruction. We do not go further in this direction.

**Open problems.**
1. Is there a finite aspherical presentation with `c_K(P) > b_2^(2)(G)`, for `K` of characteristic 0?
2. Can `c_K(P)` depend on the characteristic of `K`?
3. Let `G` have a finite aspherical presentation, and let `H^2(G; KG)` have spanning sets of arbitrarily small density, for all `K`. Is `G` sofic? Does it have defect zero?

**What is known and what is added.** The random set in statement 2 is the complement of a random complex of R. Lyons (*Random complexes and l2-Betti numbers*, arXiv:0811.2933v2, Section 4: the wired lower measure in dimension 2); that a determinantal set determines the space is his Theorem 7.11 in *Determinantal probability measures* (2003), and in general Bufetov, Qiu and Shamov (arXiv:1612.06751v3). Statement 3 is the theorem of Stallings and Swan in other words. That `H^2(G; KG)` is the cohomology with finite supports, used in statement 6, is standard. Added here: the hitting number for all infinite 2-cycles, its equality with the count for chain reroutings, and the bound in statement 4. We found no earlier source for these (searches of 2026-12-16, not exhaustive).

**Status.** Proved in `infinite-2-cycles-and-the-linear-tree-defect-proof`.
