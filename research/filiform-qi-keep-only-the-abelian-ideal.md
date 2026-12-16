---
rg: 2
id: filiform-qi-keep-only-the-abelian-ideal
kind: claim
title: In a model filiform group of class at least 3 every quasi-isometry keeps the cosets of the abelian ideal of codimension one, moves them by an affine map, and nothing else is kept
---
**In plain words.** Think of a pile of flat sheets of paper; as one moves up, the sheets slide over each other faster and faster in a fixed pattern. A map of this space that respects large distances only up to a bounded factor can do very many things, because the space is *flexible*: it can be bent in infinitely many independent ways. The theorem says what survives all of this. Sheets go to sheets up to a bounded error, and the pile is moved as rigidly as possible: sheet number `x` goes to sheet number `sigma x + c`. And this is all: every other family of parallel surfaces that the group provides is torn apart by some map.

**Setting.** `G` is the model filiform group of class `s >= 3`. Its Lie algebra has the basis `X, Y_1, ..., Y_s` with the brackets `[X,Y_i] = Y_(i+1)`, `1 <= i < s`. `V` is the abelian ideal spanned by the `Y_i`, `N = ad X` on `V`, and `U : G -> R` is the homomorphism with `U(exp X) = 1`, `U(exp V) = 0`. So the cosets of `exp V` are the sets `U = const`. `G` carries a left invariant Riemannian metric. A map *keeps* the cosets of a subgroup if the image of each coset is at Hausdorff distance at most `T` from a coset, with one `T` for all.

**Theorem.** Let `f : G -> G` be a quasi-isometry.

1. (*The sheets and their order.*) There are real numbers `sigma`, not 0, `c` and `C` with `|U(f(z)) - sigma U(z) - c| <= C` for all `z` in `G`. In particular `f` keeps the cosets of `exp V`.
2. (*Normal form.*) `f` is at bounded distance from a map `z -> h phi(z) exp(b(phi(z)))` with `h` in `G`, a graded automorphism `phi` of `G`, and a smooth map `b : G -> V` such that all derivatives `Y_i b` and the combination `X b + N b` are bounded (left invariant fields). Conversely, for every such `b` the map `z -> z exp(b(z))` is Lipschitz for large distances, and it is a quasi-isometry if on each coset of `exp V` it is bijective with a Lipschitz inverse, with one constant for all cosets.
3. (*Nothing else.*) A closed connected subgroup other than 1 and `G` whose cosets are kept by every quasi-isometry of `G` is equal to `exp V`.

**Three notions that differ.** Let `G_i = <Y_i, ..., Y_s>` for `2 <= i <= s`; these are the terms of the lower central series, and `G_2 = [G,G]`. Which cosets are kept depends on what one asks.

| asked of | `exp V` | `G_2, ..., G_s` | source |
|---|---|---|---|
| all automorphisms, exactly | kept | kept | clear |
| all biLipschitz (even quasiconformal) maps of the cone, exactly | kept | kept | Xie, Theorem 1.1 |
| all quasi-isometries, up to a bounded error | kept | lost, all by one map | this page |

So neither the automorphisms nor the cone show what a quasi-isometry keeps.

**The map for `s = 3`.** Write `z = exp(y_1 Y_1 + y_2 Y_2 + y_3 Y_3) exp(xX)`, `|y|^2 = y_1^2 + y_2^2 + y_3^2`, and let

`F = eps x^2 ((x^10 + 1 + |y|^2)^(1/10) - (x^10 + 1)^(1/10)) / 2`, `f(z) = z exp(F_xx Y_1 - F_x Y_2 + F Y_3)`,

where `F_x`, `F_xx` are derivatives in `x` with fixed `y`. For small `eps > 0` this is a quasi-isometry; it is checked by hand at the end of `qi-shear-by-homogeneous-function-loses-cosets`. It maps the points of the last term of the series as follows:

`f(exp(yY_3)) = exp(yY_3 + eps ((1+y^2)^(1/10) - 1) Y_1)`.

The point `exp(yY_3)` has distance about `|y|^(1/3)` from 1, and it is moved sideways, out of the coset of `[G,G]`, by about `eps |y|^(1/5)`. This is the power `3/5` of the distance. It is unbounded, and it is invisible on the cone.

**Consequence for the discrete groups.** Let `D` be a finitely generated group that is a lattice in `G`, for example `Z^s` extended by `Z` through a single unipotent Jordan block. Every quasi-isometry of `D` keeps the cosets of `D ∩ exp V`, up to a bounded error. The commutator subgroup of `D` is infinite, contains a finite index subgroup of the second centre and is mapped to itself by all automorphisms, but some quasi-isometry of `D` loses all its cosets.

**Comparison.**

- *Class 2* (`s = 2`, the Heisenberg group): nothing is kept, not even up to an error that depends on the coset (`qi-kept-subgroups-contain-second-centre`). So `s >= 3` is needed. In the proof three layers of `V` are used.
- *The cone.* `G` is its own asymptotic cone. X. Xie (https://arxiv.org/abs/1308.3027v1, Theorem 1.1) showed that all quasiconformal maps for the Carnot metric are finite compositions of left translations, graded automorphisms and the shears `F_h`, with a Lipschitz function `h` of one variable. These maps preserve the cosets of `exp V` and of all terms of the lower central series. He remarks that this informs about quasi-isometries "at least after passing to the asymptotic cones". The present theorem is the statement with bounded error. It differs from the statement on the cone: of all these foliations only one survives, and the function `h` of one variable is replaced by the much larger family of maps `b`. We do not use his theorem.
- *Stiff cones.* Suppose that the cone has class at least 3, that each of its biLipschitz maps is a left translation composed with a graded automorphism, and that its complexified layers below the last contain no `v`, not 0, with `ad v` of rank at most 1. Then a quasi-isometry is a left translation composed with an isomorphism, up to the second centre, and the nontrivial kept subgroups are those that contain the second centre and are kept by all automorphisms (`stiff-cone-qi-are-affine-modulo-second-centre`). For the flexible group `G` the second centre is replaced by a larger subgroup, the one generated by the second centre and all directions `v` with `dim [g,v] <= 1`.

**Question.** Let `G` be any simply connected nilpotent Lie group, and let `K(G)` be the smallest closed connected subgroup that contains the second centre and `exp(v)` for all `v` with `dim [g,v] <= 1`. By `qi-kept-subgroups-contain-rank-one-directions` a nontrivial kept subgroup contains `K(G)`. Is every closed connected subgroup that contains `K(G)`, and whose cosets are kept by all automorphisms, kept by all quasi-isometries? The answer is yes for the filiform groups above and for the stiff cones just mentioned.

**What we do not know.** The best exponent for the loss of the cosets of the commutator subgroup. The example in `qi-kept-subgroups-contain-rank-one-directions` gives the power `s/(2s-1)` of the distance, and Pansu's theorem with Xie's gives `o(distance)`.

**What we searched.** 16 December 2026: this graph; seven web searches for quasi-isometries of filiform, Engel and other nilpotent groups together with cosets, foliations, shears, central series, and "up to bounded distance"; the text of https://arxiv.org/abs/1308.3027v1, https://arxiv.org/abs/1308.3028v1, https://arxiv.org/abs/1308.3034v2, https://arxiv.org/abs/2004.09271, and the dissertation of M. Alizadeh (Bowling Green State University, August 2026) in the parts on quasi-isometries of nilpotent groups. We found no earlier statement of this kind. MathSciNet and zbMATH were not searched.
