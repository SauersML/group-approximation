---
rg: 2
id: qi-nilpotent-lie-groups-up-to-dim-six-isomorphic
kind: claim
title: Quasi-isometric simply connected nilpotent Lie groups of dimension at most six are isomorphic
---
**In plain words.** A nilpotent group is built from commuting motions in finitely many central steps. Look at such a space from farther and farther away, so that all details below the size of a city, a planet, a galaxy disappear. The theorem says that up to dimension six nothing essential is lost: if two of these spaces look the same from far away, up to a bounded factor, then they were the same from the start.

**Theorem.** Let `G` and `H` be simply connected nilpotent Lie groups of dimension at most 6. If they are quasi-isometric, they are isomorphic. So two finitely generated torsion-free nilpotent groups of Hirsch length at most 6 are quasi-isometric if and only if their real Malcev completions are isomorphic.

This is the conjecture for all nilpotent Lie groups (Conjecture 19.114 in Cornulier's survey, https://arxiv.org/abs/1212.2229) in dimension at most 6. For finitely generated nilpotent groups B. Farb and L. Mosher wrote in 2000: "It is not known whether or not the Malcev completion is a quasi-isometry invariant" (Problems on the geometry of finitely generated solvable groups, https://arxiv.org/abs/math/0005184, before Corollary 10). In general the question is open, as far as we know. (K. Das, https://arxiv.org/abs/2611.12009, announces a proof for all finitely generated torsion-free nilpotent groups; why we cannot use it yet is said in `nilpotent-l56-and-l57-are-not-quasi-isometric`.)

**What was known, and what is added.** There are 34 isomorphism classes in dimension 6 over the real numbers (W. de Graaf, https://arxiv.org/abs/math/0511668, Theorem 1), and all these groups have lattices. By Pansu's theorem two quasi-isometric groups have the same asymptotic cone, and by the theorems of Shalom and Sauer on finitely generated groups, applied to the lattices, the same Betti numbers and isomorphic real cohomology rings. In the survey the groups of dimension 6 are sorted by their cones. Six cones belong to more than one group:

| Cone | Groups `l_{6,i}` | What separates them |
|---|---|---|
| `l_{6,3}` | `i` = 3, 5, 10 | 10: Betti numbers (survey); 3 and 5: the ring |
| `l_{6,25}` | 25, 23 | the ring, by the cubic form below; according to arXiv:2104.00368, Example 2.6, the two "are not distinguished by the known quasi-isometric invariants", with a reference to the survey, which had not computed the cup products |
| `l_{6,9}` | 9, 24(1), 24(-1), 24(0) | the ring, by the cubic form |
| `l_{6,7}` | 7, 6, 11, 12, 13 | 13: Betti numbers (survey); 11, 12 and the pair 6, 7 from each other: the ring (that 11, 12 and 13 differ from 7 is stated by G. Pallier, https://arxiv.org/abs/2105.03955, Appendix A.2.2; see the remark in the route); 6 from 7: **new geometric argument** |
| `l_{6,18}` | 18, 17, 15 | 15: the ring; 17 from 18: **new geometric argument** |
| `l_{6,16}` | 16, 14 | **new geometric argument** |

For the entries "the ring" in dimension 6, except those with a reference, we found no earlier source. So exactly three pairs have the same cone and isomorphic real cohomology rings, and these need geometry:

- `l_{6,6} = l_{5,6} x R` and `l_{6,7} = l_{5,7} x R` are separated by `nilpotent-qi-cancels-euclidean-factors` and `nilpotent-l56-and-l57-are-not-quasi-isometric`.
- `l_{6,17}` and `l_{6,18}` are separated by `filiform-cone-first-deformation-is-qi-invariant` (which separates `l_{6,15}` from them as well).
- `l_{6,14}` and `l_{6,16}` are separated by `second-filiform-cone-first-deformation-qi-invariant`.

**The cubic form.** For a nilpotent Lie algebra of dimension 6 the map `w -> w^3` from `H^2` to `H^6 = R` is a cubic form. A ring isomorphism respects it up to a nonzero factor. It sees more than the ranks of the cup products: for `l_{6,25}` and `l_{6,23}` all these ranks agree, but the cubic forms are `c (f^2 - be)` and `c (f^2 + cf - be)`, a linear form times a quadratic form of rank 3 and of rank 4. For the three groups `l_{6,24}` it is a line times a conic, `(x - ty)(z^2 - xy)` with `t = 1, -1, 0`: the line meets the conic in two real points, in no real point, or touches it.

**A second proof for most pairs.** `abelian-by-line-cone-first-deformation-qi-invariant` separates, without cohomology rings, all pairs over the cones `l_{6,3}`, `l_{6,25}`, `l_{6,18}`, and all pairs over `l_{6,7}` except 6 and 11.

We searched our own graph, the web and arXiv, and Zenodo only through web search (2026-12-16), and found no earlier proof of the theorem in dimension 6.
