---
rg: 2
id: stiff-cone-qi-are-affine-modulo-second-centre
kind: claim
title: If the asymptotic cone is stiff in every layer, a quasi-isometry of nilpotent Lie groups is an isomorphism up to a bounded error, except inside the second centre; so the nontrivial connected subgroups that are kept are those that contain the second centre and are kept by all automorphisms, and quasi-isometric groups are isomorphic, in every class
---
**In plain words.** How far can a map between two nilpotent groups that respects large distances be from an isomorphism? If the far view of the groups is stiff enough, there are exactly three zones. Outside the second centre the map is an isomorphism, up to a bounded error. Between the second centre and the centre the error can grow, but only like a logarithm. In the centre it can bend as it likes. The first border cannot be moved: in every nilpotent group there are maps that bend along the whole second centre (`qi-kept-subgroups-contain-second-centre`).

**Setting.** `C` is a Carnot group of class `s >= 2` with Lie algebra `c = V_1 + ... + V_s`. We assume (A) of `rigid-cone-nilpotent-groups-qi-iff-isomorphic`: every biLipschitz homeomorphism of `C` is a left translation composed with a graded automorphism. For `1 <= j <= s-1` consider

- `(B_j)` for `1 <= k <= j` there is no `v`, not 0, in the complexification of `V_k` such that `ad v` has rank at most 1 on the complexification of `c`.

`(B_1)` is the condition (B) of that page: `C` is rigid. We say that `C` is *stiff in every layer* if (A) and `(B_(s-1))` hold. `G`, `H` are simply connected nilpotent Lie groups with asymptotic cone `C`; `H_1 = H, H_2 = [H,H], ...` is the lower central series. On this page *affine* means a left translation composed with an isomorphism, graded or not.

**Theorem 1.** Assume (A) and `(B_j)`, and let `f : G -> H` be a quasi-isometry.

1. There are an isomorphism `phi : G/G_j -> H/H_j`, an element `h` of `H` and a constant `K` such that the image of `f(z)` in `H/H_j` is at distance at most `K` from that of `h` times `phi(z)`, for all `z` in `G`.
2. If `2j >= s+1`, then `phi` is induced by an isomorphism `G -> H`.

**Theorem 2.** Let `C` be stiff in every layer and `s >= 3`. Then `H_(s-1)` is the second centre `Z_2(H)` and `H_s` the centre `Z(H)`, and

1. `G` and `H` are quasi-isometric if and only if they are isomorphic;
2. every quasi-isometry `f : G -> H` is at bounded distance from a map `z -> h phi(z) k(z)` with `h` in `H`, an isomorphism `phi : G -> H` and a map `k : G -> Z_2(H)`; modulo the centre, `|k(zg) - k(z)| <= K log(2+|g|)` for all `z, g` in `G`;
3. let `M`, not 1, be a closed connected subgroup of `G`. Every quasi-isometry of `G` keeps the cosets of `M` if and only if `M` contains `Z_2(G)` and every automorphism of `G` keeps the cosets of `M`. (A map *keeps* the cosets of `M` if there is `T` such that the image of each coset is at Hausdorff distance at most `T` from a coset. For example this holds for all automorphisms if `M` is mapped to itself by all of them.)

In 2 the second centre cannot be replaced by a smaller closed connected subgroup, and the logarithm cannot be replaced by a function that grows more slowly.

**Examples.**

- *A group of dimension 13 that is stiff in every layer.* Let `C` be the quotient of the free nilpotent Lie group of class 5 on two generators `u, v` by the relation `(ad u)^3 [u,v] + (ad v)^3 [u,v] = 0`. Its layers have dimensions 2, 1, 2, 3, 5. The second centre has dimension 8, and the quotient by it is the free group of class 3, of dimension 5. So every quasi-isometry of this group induces on the 5-dimensional quotient, up to a bounded error, a left translation composed with an automorphism (which need not be graded).
- *Unipotent upper triangular real `n x n` matrices, `n >= 5`.* Class `s = n-1`. (A) is Theorem 1.3 of B. Kleiner, S. Mueller and X. Xie (https://arxiv.org/abs/2201.01648), and `(B_(s-2))` holds, but `(B_(s-1))` does not. So every quasi-isometry is an isomorphism, up to a bounded error, modulo the third centre `H_(s-2)`.

**Corollary.** Let `n >= 4`. Two simply connected nilpotent Lie groups whose asymptotic cone is the group of unipotent upper triangular real `n x n` matrices are quasi-isometric if and only if they are isomorphic. Two finitely generated torsion-free nilpotent groups with this cone are quasi-isometric if and only if their real Malcev completions are isomorphic. (For `n <= 6` this was known from `rigid-cone-nilpotent-groups-qi-iff-isomorphic`.)

**Idea.** In our earlier theorem the error in the first layer is a sum over all scales `2^i` of bounded terms, so it is at most a logarithm. The new point: one layer higher the map is stiff, too. This expresses the error in the first layer by averages of ONE bounded function over balls of radius `2^i`, and the terms are the differences of the averages for `2^i` and `2^(i+1)`. So the sum telescopes and is bounded. Then the first layer can be made exact, and the same step works for the second layer, and so on, as long as there is a stiff layer above. The last layer is the centre, so the process stops at the second centre.

**Relation to earlier results.** Pansu's theorem gives (A) for the quaternionic Heisenberg groups; they have class 2, and there the second centre is everything. For fibres, see the questions of X. Xie quoted in `nilpotent-qi-may-lose-fibres-logarithmically`. E. Le Donne and X. Xie (https://arxiv.org/abs/1501.02391) study quasisymmetric maps that send fibres to fibres; there this is an assumption, here nothing is assumed about cosets. M. Alizadeh, H. Liang, X. Xie and Q. Zhou (in preparation; reported in the dissertation of M. Alizadeh, Bowling Green State University, August 2026, Chapter 6) study quasi-isometries that are assumed to preserve a given pattern of cosets of several subgroups. If the pattern is rich enough and the group has class 2 or is free nilpotent, they show that such a map is at finite distance from a left translation composed with an isomorphism. There, too, the map descends to the quotients by the terms of the upper central series, but because of the pattern. Without a pattern this fails for the quotient by the centre, and Theorem 2 says when it holds for the quotient by the second centre. That a quasi-isometry can bend in the last layer, in every simply connected nilpotent Lie group, is due to X. Xie (shear maps, https://arxiv.org/abs/1308.3034, Theorem 2.4). K. Das (https://arxiv.org/abs/2611.12009v1) announces the second statement of the corollary for all finitely generated torsion-free nilpotent groups; we do not use this, see `nilpotent-l56-and-l57-are-not-quasi-isometric`.

**What we searched.** 16 December 2026: as in `qi-kept-subgroups-contain-second-centre` and `rigid-cone-nilpotent-groups-qi-iff-isomorphic`. We found no earlier statement of this kind. MathSciNet and zbMATH were not searched.

**What is open.**

- For the unipotent matrices the border lies between the third and the second centre. Where? A natural guess: if every complex `v` with `ad v` of rank at most 1 lies in the second centre, then the border is the second centre.
- Part 2 of Theorem 1 for `2j <= s`.
- Which subgroups are kept if the cone is flexible? For the model filiform groups of class at least 3 the answer is in `filiform-qi-keep-only-the-abelian-ideal`: only the abelian ideal of codimension 1. A guess for all groups is stated there.
