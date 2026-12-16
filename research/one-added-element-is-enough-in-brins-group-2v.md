---
rg: 2
id: one-added-element-is-enough-in-brins-group-2v
kind: claim
title: In Brin's group 2V, and in the group of all homeomorphisms of the Cantor set, one added element turns every finite set into a tile
distinct_from:
  groups-containing-v-have-linear-tile-cost: that gives tiles with at most 3m − 2 elements for all groups of homeomorphisms of the Cantor set that contain V; this gives m + 1, but only for groups in which one can also shear in two directions, such as 2V. For V itself this page proves nothing.
  completing-finite-sets-counts-direct-factors: that computes the number of added elements for groups with few commuting directions; the groups here contain direct powers of themselves of every size, and still one element is enough.
---

**In plain words.** A finite set in a group is a *tile* if copies of it fill the group without gaps and overlaps. Many finite sets are not tiles. How many elements must one add? In a product of n free groups the answer is n: every commuting direction costs one element (`tile-cost-counts-the-factors`). Brin's group 2V contains products of any number of free groups, so one could expect that no fixed number is enough. The opposite is true. One element is always enough.

**Definitions.** `C` is the Cantor set of all infinite sequences of zeros and ones. A *rectangle* in `C × C` is a set `αC × βC`, where `α`, `β` are finite words. *Brin's group* `2V` consists of all ways to cut `C × C` into finitely many rectangles and to map them to the rectangles of another such cutting by replacing prefixes, `(αu, βv) ↦ (α′u, β′v)`. In the same way `nV` acts on `Cⁿ`, and `1V` is Thompson's group `V`. A finite set `T` in a group `G` is a *tile* if `G` is a disjoint union of left translates `cT`. The *completion number* `k(G)` is the smallest `k` such that every nonempty finite set `F ⊂ G` lies in a tile with at most `|F| + k` elements.

## Statement

**1. (Criterion.)** Let `G` be a group, `F ⊂ G` a finite set with `1 ∈ F`, `R = FF⁻¹ ∖ {1}` and `z ∈ G`. Suppose that the following products are never `1`:

- (P) `z f_1⁻¹ z f_2⁻¹ ⋯ z f_n⁻¹` with `n ≥ 1` and `f_i ∈ F`;
- (W) `z⁻¹ r_1 z^{ε_2} r_2 z^{ε_3} ⋯ r_{n−1} z` with `n ≥ 2`, signs `ε_1 = −1, ε_2, …, ε_{n−1}, ε_n = 1`, and `r_i ∈ R ∪ {1}`, where `r_i ≠ 1` whenever `ε_i ≠ ε_{i+1}`.

Then `F ∪ {z}` is a tile of `G`.

**2. (Homeomorphisms.)** Let `X` be the Cantor set and `G` a group of homeomorphisms of `X` with three properties.

- *(Cut and paste)* Every homeomorphism of `X` that agrees with elements of `G` on the pieces of a finite partition of `X` into clopen sets lies in `G`.
- *(All pieces are alike)* For any two nonempty clopen sets `A, B ≠ X` there is `g ∈ G` with `gA = B`.
- *(Two directions)* There are a nonempty clopen set `K ≠ X`, a nonempty compact space `Y` and a homeomorphism `K ≅ C × C × Y` such that `G` contains all homeomorphisms that act on `K` as `g × id_Y` with `g ∈ 2V` and that fix all points outside `K`.

Then for every finite set `F ⊂ G` with at least two elements there is `z ∈ G` such that `F ∪ {z}` is a tile. So `k(G) = 1`.

**3. (Examples.)** This holds for Brin's groups `nV` with `n ≥ 2` and for the group of all homeomorphisms of the Cantor set.

## Why one element is enough

Think of a free group and a long new element `z`. Every element `x` of the group has an edge from `xz⁻¹` to `x`, and one end of the tree tells in which direction this edge points. Then the group can be tiled outwards along the edges. The criterion says that much less than a free group is needed. Only words in which `z` and *single* elements of the finite set `R` take turns must be nontrivial. The directions of the edges are then found by pure logic: they have to satisfy conditions of the form "if this, then that", and such a system has a solution unless some chain of conclusions leads from a statement to its opposite.

So we need an element `z` that is entangled with `F` in no such word. Take a point and let the word act on it, letter by letter. If every letter from `R` moves the point, the word cannot be trivial. But an element of `R` may move only a small part of the space. So before each letter `r`, the point must have been brought to a place that `r` moves. The point has to *know the word in advance*.

In two dimensions it can. The first coordinate of the point contains the list of all places that it still has to visit. The second coordinate is a store for what is no longer needed. The element `z` reads the next place from the first coordinate, brings the point there, and writes on top of the second coordinate where the point came from. This is the baker's map: it stretches in one direction and squeezes in the other, and nothing is forgotten, so it is invertible.

**Why not Thompson's group V?** There a point has one coordinate only. What `z` writes would lie on top of what it still has to read. In fact 2V and V differ in this respect: `ℤ² * ℤ` is a subgroup of 2V, but not of V (`z2-free-z-does-not-embed-in-thompson-v`, by Bleak and Salazar-Díaz). So if `F` contains a basis of a subgroup `ℤ²` of V, then no element `z` of V is free from this subgroup. This does not show that more elements are needed in V.

## What was known

That these groups are monotileable is in `micro-supported-groups-are-monotileable`. Tiles with at most `3m − 2` elements for `m` given elements are in `groups-containing-v-have-linear-tile-cost` (by ga-trees). For `m = 2` the number 3 is best possible (`op-small-tiles-in-groups-containing-v`), so the bound `m + 1` is sharp there. For free groups and acylindrically hyperbolic groups without finite normal subgroups one added element is enough by MacManus and Mineh, [arXiv 2401.09545](https://arxiv.org/abs/2401.09545), who credit the idea to Akhmedov. Baker's maps in 2V are due to Brin. That `ℤ² * ℤ` lies in 2V is credited to Corwin in Kato, [arXiv 1611.06032](https://arxiv.org/abs/1611.06032) (seen in a search result, not read). We found no earlier statement on tiles in Brin's groups (this graph and two web searches, 2026-12-16; a short search only).

## Questions

1. Is `k(V)` finite for Thompson's group `V`? Is it 1?
2. Which countable groups `G` have the following property: for every finite set `R ⊂ G ∖ {1}` there is `z ∈ G` such that no word of the forms (P) and (W) is trivial, where in (P) all `f_i⁻¹ ∈ R ∪ {1}` are allowed? By the criterion all of them have `k(G) ≤ 1`: take `R = FF⁻¹ ∖ {1}`, after a translation such that `1 ∈ F`. No nontrivial amenable group has the property. (A remark of the reader. Otherwise Steps 1 and 2 of the proof give a set `I = A ∪ B` with `A = Mz⁻¹` and `B = G ∖ M`. For a mean on `G` that is invariant under right multiplication `I` has the measure 1. But `Ir` is disjoint from `I` for `r ∈ R`, and has the measure 1 too.) A product `G_1 × G_2` of two groups with at least 3 and at least 2 elements does not have it either: let `R` contain elements `a`, `a′`, `(a′a)⁻¹` of `G_1` and `b`, `b⁻¹` of `G_2`, all different from 1. Then `z⁻¹ · a · z b z⁻¹ · (a′a)⁻¹ · z b⁻¹ z⁻¹ · a′ · z` is a word of the form (W), and it is trivial for every `z`, since `z b z⁻¹` lies in `G_2` and commutes with `G_1`.
