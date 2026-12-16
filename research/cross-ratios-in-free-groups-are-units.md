---
rg: 2
id: cross-ratios-in-free-groups-are-units
kind: claim
title: The numbers in the geometry of a free group are units of a ring of integer series; so no cross-ratio of four elements is rational or algebraic, no four elements are harmonic, and a quadrangle of elements never has all its three diagonal points
distinct_from:
  free-group-elements-are-points-of-a-geometry: that page has the geometry and theorems on finite sets; this page says which numbers occur as cross-ratios.
  pappus-fails-for-elements-of-free-groups: that page shows that the numbers do not commute; this page shows that they are units and never rational.
artifacts:
  - research/artifacts/geometry/quadrangle-two-diagonal-points.svg
---

**In plain words.** The elements of a free group are the points of a geometry, and its lines are the maximal subgroups with two generators (`free-group-elements-are-points-of-a-geometry`). In a geometry with coordinates, four points on a line have a cross-ratio, and in this way a geometry has its own numbers. For a free group these numbers are very special: each of them, and also 1 minus it, can be inverted in a ring of series with *integer* coefficients. Among the ordinary numbers there is none with this property. So the numbers of a free group are never fractions like -1, 2 or 1/2.

**Setting.** Let `F` be a free group with basis `X`. Choose an order on `F` that is invariant under multiplication from both sides. Let `R = ℤ((F))` and `K = ℚ((F))` be the rings of formal series with coefficients in `ℤ` and `ℚ` whose support is a well-ordered subset of `F` (Malcev, Neumann). `K` is a skew field and contains `ℚ[F]`. Let `Ω = K ⊗_{ℤ[F]} I_F` with the augmentation ideal `I_F`, a left vector space over `K`, and `e_g = 1 ⊗ (g − 1)`. The *point* of `g ≠ 1` is the subspace `Ke_g`. A *line* is a subspace of dimension 2.

*Cross-ratio.* Let `a, b, c, d` be four different points on a line. Choose vectors `a'` in `a` and `b'` in `b` such that `a' + b'` is in `c`. Then `a' + λb'` is in `d` for exactly one `λ ∈ K`. Another choice changes `λ` into `κλκ⁻¹` with `κ ∈ K`, `κ ≠ 0`. So the cross-ratio `(a, b; c, d)` is a conjugacy class of `K`. The points are called *harmonic* if `λ = −1`.

## Statement

**1.** Two elements `g, h ≠ 1` of `F` have the same point if and only if they commute.

**2.** Let `a, b, c, d` be the points of four elements `≠ 1` of `F`, all different and on one line. Then their cross-ratio contains an element `λ` such that `λ` and `1 − λ` are units of the ring `R`.

**3.** Such a cross-ratio is transcendental over `ℚ`. In particular it is never a rational number, and there are no four harmonic elements in a free group.

**4.** Let `a, b, c, d ∈ F` be four elements of a subgroup with three generators, such that no three of them lie in a subgroup with two generators. Then there are no three elements `p, q, r ≠ 1` of `F` such that each of the six triples `{a, b, p}`, `{c, d, p}`, `{a, c, q}`, `{b, d, q}`, `{a, d, r}`, `{b, c, r}` lies in a subgroup with two generators.

![Four words of a free group; two of the three diagonal points are words, the third one is missing](artifacts/geometry/quadrangle-two-diagonal-points.svg)

## What this says

- **An example.** The points of `x, y, xy, yx` have the cross-ratio `(xy)⁻¹`: with `a' = e_x` and `b' = x e_y` we have `a' + b' = e_{xy}` and `a' + (xy)⁻¹b' = y⁻¹e_{yx}`.
- **The geometry is defined over the integers.** Part 2 is a noncommutative form of a property of the matroids of graphs: there one can choose vectors with integer coordinates such that all nonzero determinants are 1 or -1. Here only the numbers on lines are considered.
- **The figure of Fano is always incomplete.** Four points in general position in a plane have three *diagonal points*, where opposite sides meet. By part 4 they are never all three elements of the group. (Elements are on a line of `Ω` if and only if they lie in a subgroup with two generators. This follows from the theorem used for part 4, because the division closure of `ℚ[F]` in `K` is the universal skew field of fractions, by J. Lewin.) For `x, y, z, xyz` two of them are, `xy` and `yz`.
- **Desargues.** The elements `≠ 1` of a free group give points in a space over a skew field, where commuting elements give the same point. So the theorem of Desargues holds whenever its points are elements. Each five elements `g_0, ..., g_4` of `F` in general position give such a figure: its points are the ten quotients `g_i⁻¹g_j`, and its lines are the ten triples `i, j, k`, because `g_i⁻¹g_j · g_j⁻¹g_k = g_i⁻¹g_k`.

## What was known, and what we predicted

Part 1 is known. Part 4 rests on a theorem of A. Jaikin-Zapirain (arXiv 2403.09515v2, Theorem 3.12): the rank of a finite set of elements is the same number in characteristic 0 and in characteristic 2. Units `λ` for which `1 − λ` is a unit, too, are known in number theory as *exceptional units*, and in the theory of matroids over (skew) partial fields they are the possible cross-ratios (R. Pendavingh and S. van Zwam, arXiv 1106.3088; from memory). We found no earlier statement on cross-ratios of elements of a free group (this graph and one web search, 2026-12-16).

That no cross-ratio is rational, and part 4, were written on `notes/generators-like-vectors.md` as prediction 7 before the test (commit 01ce6ea3a). In our random test of about 530000 quadrangles of words of length at most 3 in three letters none had three diagonal points among all elements of the group; 6404 had two. The reader of the proof wrote a separate program and went through 1863378 quadruples of such words in general position, with diagonal points up to length 5: 16746 have two, none has three.

## Questions

1. **Does every figure of Desargues come from five elements?** Take ten different points `p_ij` (`0 ≤ i < j ≤ 4`) of a free group such that `p_ij, p_jk, p_ik` are on a line for all `i, j, k`, and these ten lines are different. We know two families. (a) `g_i⁻¹g_j` is in `p_ij` for five elements `g_i`. (b) One index is special, say 0, and there are `t, g_1, ..., g_4` with `g_i⁻¹tg_i` in `p_0i` and `g_i⁻¹g_j` in `p_ij`. We predict that there are no others (prediction 6 on the same page), and the same for four lines with their six meeting points. Among the 87 points given by words of length at most 3 in three letters this is true: there are 450 figures of Desargues, 408 of type (a) and 42 only of type (b), and 1382 figures of four lines, 1118 of type (a) and 264 only of type (b). (The figures of four lines are complete for these points. For figures of Desargues only those with all ten points among the 87 were counted.) There is no proof, and longer words were not tested.
2. Which units occur as cross-ratios?
3. Is there a form of part 2 for determinants in higher dimension?
