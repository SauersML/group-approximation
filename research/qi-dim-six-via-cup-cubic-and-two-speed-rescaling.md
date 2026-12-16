---
rg: 2
id: qi-dim-six-via-cup-cubic-and-two-speed-rescaling
kind: route
title: Go through the cones shared by several groups of dimension six; the cubic form on H^2 separates most of them and two-speed rescaling the rest
target: qi-nilpotent-lie-groups-up-to-dim-six-isomorphic
artifacts:
  - research/artifacts/nilpotent-dim-six-cohomology-rings.py
requires:
  - nilpotent-l56-and-l57-are-not-quasi-isometric
  - filiform-cone-first-deformation-is-qi-invariant
  - second-filiform-cone-first-deformation-qi-invariant
  - nilpotent-qi-cancels-euclidean-factors
---
**Known theorems used.** Pansu: quasi-isometric simply connected nilpotent Lie groups have isomorphic asymptotic cones; in particular they have the same dimension. Sauer (Homological invariants and quasi-isometry, Geom. Funct. Anal. 16 (2006), 476-515; Theorem 1.5 in https://arxiv.org/abs/math/0312129v2): quasi-isometric finitely generated nilpotent groups have isomorphic real cohomology rings, as graded rings. Nothing else about the ring is used, except that `H^6` is one-dimensional. All Lie algebras in the table have rational structure constants, so the groups contain lattices, and the theorem applies to them; the real cohomology of a lattice is that of the Lie algebra (Nomizu).
(For all simply connected nilpotent Lie groups see T. Gotfredsen and D. Kyed, https://arxiv.org/abs/1904.03862.)

**Dimension at most 5.** This is the corollary in `nilpotent-l56-and-l57-are-not-quasi-isometric`.

**Dimension 6.** We take from Section 19 of Cornulier's survey the list of the 34 groups by their cones; the list of the groups is Theorem 1 in https://arxiv.org/abs/math/0511668. There are 24 pairs of groups with the same cone. If a cone belongs to one group only, Pansu's theorem is enough; this includes all groups of nilpotency class at most 2. The other cones are those in the table of the target. We go through them. We write `12 = 3` for `[x_1,x_2] = x_3`, as in https://arxiv.org/abs/2008.01211, Tables 3 and 4. Let `x^1, ..., x^6` be the dual basis and `ij = x^i ^ x^j`, `ijk` and so on in the same way. Then `d x^k` is minus the sum of all `ij` with `ij = k` in the list of brackets.

For each algebra we give representatives of a basis of `H^2`, a general element `w` with coefficients `a, b, c, ...`, and the *cubic form* `q(w) = w^3/6` in `H^6 = R 123456`. A product `ij kl mn` of six different indices counts with the sign of the permutation. All bases, cubic forms, ranks and kernels below were computed by hand, computed again by the referee, and confirmed in exact arithmetic by the script in the artifact. If the rings of two algebras are isomorphic, there is a linear isomorphism of the spaces `H^2` that carries one cubic form to a nonzero multiple of the other.

*Cone `l_{6,3}`.* The group 10 has other Betti numbers than 3 and 5 (survey).

- 3: `12 = 3, 13 = 4`. `H^2`: `14, 23, 56, 15, 16, 25, 26` with coefficients `a, b, e, ...`. `q = a b e`.
- 5: `12 = 3, 13 = 25 = 4`. `H^2`: `14 + 35, 23, 56, 15, 16, 25, 26` with coefficients `a, b, e, *, *, *, f`. `q = a (b e + a f)`.

The first is a product of three linear forms. In the second the quadratic factor has rank 4, so it is irreducible.

*Cone `l_{6,25}`.*

- 25: `12 = 3, 13 = 5, 14 = 6`. `H^2`: `15, 16, 23, 24, 46, 26 - 34` with coefficients `c, d, b, *, e, f`. `q = c (f^2 - b e)`.
- 23: `12 = 3, 13 = 24 = 5, 14 = 6`. `H^2`: `15 + 26, 16, 23, 24, 46, 26 - 34`, the same names. `q = c (f^2 + c f - b e)`.

The quadratic factors `f^2 - be` and `(f + c/2)^2 - be - c^2/4` have ranks 3 and 4. Both are irreducible, so an isomorphism of the cubic forms would map the one to a multiple of the other.

*Cone `l_{6,9}`.*

- 9: `12 = 3, 13 = 4, 23 = 5`. `H^2`: `14, 25, 15 + 24, 16, 26`. The index 3 does not occur, so `q = 0`.
- 24(t), `t = 1, -1, 0`: `12 = 3, 13 = 26 = 4, 23 = 5`, and `[x_1,x_6] = t x_5`. `H^2`: `14 + 36, 25 - t 36, 15 + 24, 16, 26` with coefficients `x, y, z, *, *`. `q = (x - t y)(z^2 - x y)`.

So 9, where `q = 0`, is separated from the other three, where `q` is not 0. For these the linear factor and the conic `z^2 = xy` are determined by `q`. On the line `x = t y` the conic becomes `z^2 = t y^2`. It has two real points for `t = 1`, none for `t = -1`, and one double point for `t = 0`.

*Cone `l_{6,7}`.* The group 13 has other Betti numbers than the rest (survey). For 7, 6, 12, 11 let `12 = 3, 13 = 4, 14 = 5`, and in addition nothing for 7, `23 = 5` for 6, `26 = 5` for 12, `23 = 26 = 5` for 11. `H^2` has the basis

`A, 16, 23, 25 - 34, 26` with coefficients `a, d, b, g, f`, where `A = 15` for 7, `15 + 24` for 6, `15 + 36` for 12, `15 + 24 + 36` for 11.

The cubic form is `g (a f - d g)` for 7, 6 and 12, and `a^3 + g (a f - d g)` for 11. The last one is irreducible: it is linear in `f` and `d`, with the coefficients `ag` and `-g^2`, whose common factor `g` does not divide `a^3`. So 11 is separated from 7, 6, 12.

*12 from 7.* Let `I` be the set of all `w` in `H^2` with `x w = 0` for all `x` in `H^1`, and `K` the kernel of the product map from the tensor product of `H^1` and `H^2/I` to `H^3`. In both cases `I` is spanned by `16` and `26`, and `H^3` contains the independent classes `125, 234, 236, 156, 256 - 346`. Write `h` for the class of `25 - 34`. The exact form `d(35)` gives `134 = -125` for 7 and `134 = -125 - 236` for 12. So

- 7: `1 A = 0`, `1 23 = 0`, `1 h = 2 125`, `2 A = -125`, `2 23 = 0`, `2 h = -234`, `6 A = 156`, `6 23 = 236`, `6 h = 256 - 346`;
- 12: the same except `1 h = 2 125 + 236` and `2 A = -125 + 236`.

So `K` is spanned by `1 (x) A`, `1 (x) 23`, `2 (x) 23` and one more element. For 7 this is `1 (x) h + 2 (2 (x) A)`, so `K` lies in `P (x) (H^2/I)` for the plane `P` spanned by the classes of `x^1` and `x^2`. For 12 it is `1 (x) h + 2 (2 (x) A) - 3 (6 (x) 23)`, and there is no plane `P` with this property. So the rings are not isomorphic.

*12 from 6, and 6 from 7.* The rings of `l_{5,6}` and `l_{5,7}` are isomorphic (survey, Section 19), so by the Künneth formula those of `6 = l_{5,6} x R` and `7 = l_{5,7} x R` are. So 12 is separated from 6 as well. If 6 and 7 were quasi-isometric, then by `nilpotent-qi-cancels-euclidean-factors` so would be `l_{5,6}` and `l_{5,7}`: their cone is the model filiform group, in which no nonzero element of the first layer is central. This contradicts `nilpotent-l56-and-l57-are-not-quasi-isometric`.

*Cone `l_{6,18}`.* This is Corollary 2 of `filiform-cone-first-deformation-is-qi-invariant`. (The group 15 is also separated by the ring: with coefficients `a` of `16, 16 + 24, 16 + 25` and `g` of `25 - 34`, the cubic form is `-a g^2` for 18 and 17, and `-a g (a + g)` for 15.)

*Cone `l_{6,16}`.* This is the corollary of `second-filiform-cone-first-deformation-qi-invariant`.

This proves the theorem for Lie groups. A finitely generated torsion-free nilpotent group is quasi-isometric to its real Malcev completion, whose dimension is the Hirsch length. QED

**The three pairs with isomorphic rings** (this is not used in the proof). For 6 and 7 see above. For 17 and 18 all products of `H^1` with `H^1` vanish, the only nonzero product of `H^1` and `H^2` is `2 (25 - 34) = -234`, and the cubic forms agree; the rest follows by Poincare duality, since the symplectic group is transitive on nonzero vectors of `H^3`. Now 14 and 16. For both, `b_1 = b_2 = 2`, and all products `H^1 x H^1`, `H^1 x H^2`, `H^2 x H^2` and `H^1 x H^3` are 0. By Poincare duality only the pairings `H^i x H^(6-i) -> H^6` are left, and these are perfect; the one on `H^3` is alternating.

**The rank of `H^2 x H^2 -> H^4` for `l_{6,7}`, `l_{6,12}` and `l_{6,11}`, written out.** This is not used in the proof. We write it out because our value, 4 in all three cases, differs from the values 2, 3, 3 in Appendix A.2.2 of https://arxiv.org/abs/2105.03955. Let `h = 25 - 34`, and let `A` be `15`, `15 + 36`, `15 + 24 + 36` for 7, 12, 11.

*Exact forms.* `d` of the three-forms `235, 245, 246, 345, 346, 356, 456` is, up to sign,

- 7: `1234, 1235, 1236, 1245, 1246, 1256 + 1346, 1356`;
- 12: the same with `1245 + 2346` in place of `1245`;
- 11: the same as for 12 with `1356 - 2346` in place of `1356`.

For example `d(356) = (dx^3) 56 - x^3 (dx^5) 6 = -1256 + 3146 = -1256 - 1346` for 7. The other three-forms give nothing new, so these seven forms span the exact four-forms.

*Products.* All products of two of the classes `A, 16, 23, h, 26` that are not in this table are exact.

| | 7 | 12 | 11 |
|---|---|---|---|
| `h h` | `-2 2345` | `-2 2345` | `-2 2345` |
| `h 26` | `-2346` | `-2346` | `-2346` |
| `h 16` | `1256 - 1346`, that is `2 1256` modulo exact forms | the same | the same |
| `A h` | `-1345` | `-1345 - 2356` | `-1345 - 2356` |
| `A 26` | `-1256` | `-1256` | `-1256` |
| `A A` | 0 | `-2 1356`, exact | `2 1245 - 2 1356 - 2 2346`, that is `-6 2346` modulo exact forms |

For example `h h = -2 (25)(34) = -2 2534 = -2 2345`. So in each case the image is spanned by the classes of `2345`, `2346`, `1256` and `A h`, and no nonzero combination of these four lies in the span of the exact forms. So the rank is 4.

*Comparison.* For 7 the appendix gives the image as the span of `1345` and `2346`. The classes of `h h`, a multiple of `2345`, and of `h 16` are missing there; `2345` is not in the list of exact forms printed there either. For 11 and 12 the appendix uses another numbering, in which `h` is `26 - 45`, and there too the square of `h` is missing. So the ranks do not separate these rings. The conclusion of the appendix, that the rings of 11 and 12 differ from that of 7, is right; it follows from the invariants above.
