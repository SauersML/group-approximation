---
rg: 2
id: pappus-fails-for-elements-of-free-groups
kind: claim
title: The theorem of Pappus fails for nine short words in a free group of rank 3, and the error is a commutator; so the elements of a free group are like vectors, but over no commutative field
distinct_from:
  free-group-elements-are-points-of-a-geometry: that page has the geometry and theorems that hold in it, such as Sylvester-Gallai; this page has a classical theorem that fails.
artifacts:
  - research/artifacts/geometry/pappus-broken.svg
---

**In plain words.** The elements of a free group are the points of a geometry, and its lines are the maximal subgroups with two generators (`free-group-elements-are-points-of-a-geometry`). Many theorems on points and lines hold there. The theorem of Pappus does not. We give nine short words that form the figure of Pappus, with eight of its nine lines. The last three points should lie on a line, but they do not. The third of them is, up to conjugation, the commutator of the two others. So one can see in the figure that the group is not commutative.

**Setting.** Let `G` be a group and `D` a skew field that contains the group ring `ℤ[G]`. Let `Ω = D ⊗_{ℤ[G]} I_G` with the augmentation ideal `I_G`, a left vector space over `D`, and `e_g = 1 ⊗ (g − 1)`. The *rank* `r(A)` of a set `A ⊂ G ∖ {1}` is the dimension of the span of the `e_g`, `g ∈ A`. A *point*, *line* or *plane* is a subspace of `Ω` of dimension 1, 2 or 3. An element `g ≠ 1` stands for the point `De_g`; for example `g` and `g²` stand for the same point. Elements are *collinear* if they have rank at most 2 together. For example, all elements different from 1 of a subgroup with two generators are collinear. For a free group and the universal skew field of fractions of `ℚ[G]`, elements are collinear if and only if they lie in a subgroup with two generators.

## Statement

Let `x, y, z ∈ G` be three elements of rank 3, for example three elements of a basis of a free group. We write `[g, h] = ghg⁻¹h⁻¹`. Let

- `a_1 = x`, `a_2 = zy`, `a_3 = (zy)⁻¹x`,
- `b_1 = y`, `b_2 = x(yz)⁻¹`, `b_3 = xz⁻¹`,
- `c_3 = yz`, `c_2 = z⁻¹x`, `c_1 = z [c_3⁻¹, c_2] z⁻¹`.

**1.** The three `a_i` are collinear, and so are the three `b_i`. For `{i, j, k} = {1, 2, 3}` the elements `a_i, b_j, c_k` are collinear. These are eight different lines. They are all in the plane spanned by `x, y, z`, the lines of the `a_i` and of the `b_i` are different, the six elements `a_i, b_i` are six different points, none of which is on both lines, and `c_k` is the only point on both lines `a_ib_j` and `a_jb_i`.

**2.** The elements `c_1, c_2, c_3` are not collinear.

**3.** So if `r(G) ≥ 3`, then the theorem of Pappus is false for the elements of `G`, and there is no map from `G ∖ {1}` to a vector space over a commutative field that preserves the rank of all finite sets.

![The figure of Pappus with nine words; eight lines are straight, the ninth is broken](artifacts/geometry/pappus-broken.svg)

## What this says

- **Noncommutative numbers are necessary.** The rank of elements of a free group obeys the rules for vectors. By part 3 these vectors cannot have coordinates in the real or complex numbers or in any other commutative field, as soon as the rank is at least 3. Nine words with at most six letters are enough to see this.
- **The error is a commutator.** The vector of `c_1` differs from a vector of the line through `c_2` and `c_3` by `(1 − c_1)e_z`, and `c_1` is a conjugate of `[c_3⁻¹, c_2]`. In the same spirit, a projective plane over a skew field satisfies the theorem of Pappus if and only if the skew field is commutative.
- **Many groups are like this.** For nontrivial torsion-free finitely generated groups that satisfy the strong Atiyah conjecture and Linnell's skew field, `r(G) = 1 + b`, where `b` is the first L²-Betti number. So the theorem of Pappus fails for all these groups with `b ≥ 2`, for example for the groups of closed orientable surfaces of genus at least 2.
- **Our prediction was wrong.** Before the test we had written on `notes/generators-like-vectors.md` that the theorem of Pappus holds for elements of free groups, because each point is a commutative subgroup. Then we computed all hexagons whose corners are words of length at most 3 in three letters. In 3576 of them all three meeting points are elements of the group. In 3216 cases these are collinear, and in 360 cases they are not. The example above is one of the shortest. So the prediction was refuted by the first test.

## What was known

That a projective plane over a skew field satisfies the theorem of Pappus only if the skew field is commutative is classical (Hilbert). The matroid of nine points with eight of the lines of Pappus is called the *non-Pappus matroid*. It is known to be representable over skew fields, but over no commutative field (A. W. Ingleton 1971; from memory; see also R. Pendavingh and S. van Zwam, [arXiv 1106.3088](https://arxiv.org/abs/1106.3088), seen in a search result). For the geometry of groups see `free-group-elements-are-points-of-a-geometry` and `matroid-of-generators-and-sharp-gaps`; it goes back to J. Peterson and A. Thom, and to A. Jaikin-Zapirain. The idea to test the theorem of Pappus with products that do not commute is due to ga-l2. We found no earlier statement on elements of groups (this graph and one web search, 2026-12-16).

## Questions

1. For which hexagons in a free group does the theorem of Pappus hold? In the test this was so in nine of ten cases.
2. Which finite matroids are given by elements of free groups? All that are given by graphs are (ga-l2), and the non-Pappus matroid shows that not all of them come from a commutative field.
