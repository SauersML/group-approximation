---
rg: 2
id: qi-kept-subgroups-contain-second-centre
kind: claim
title: If every quasi-isometry of a simply connected nilpotent Lie group keeps the cosets of a nontrivial connected subgroup, then this subgroup contains the second centre
---
**In plain words.** Proofs of rigidity often begin with the sentence "the fibres are kept": a map that respects large distances must send the cosets of some subgroup near to such cosets. For which subgroups can this be true at all? The *second centre* consists of the elements whose commutators with everything are central. A nontrivial connected subgroup that does not contain all of it is always lost: there is a quasi-isometry such that the image of every coset has infinite Hausdorff distance from every coset.

**Setting.** `G` is a simply connected nilpotent Lie group with a left invariant Riemannian metric, `|g|` is the distance from 1, `Z(G)` is the centre, and `Z_2(G)` is the preimage of the centre of `G/Z(G)`. A map *keeps* the cosets of `M` if there is `T` such that the image of each coset is at Hausdorff distance at most `T` from a coset.

**Theorem.** Let `M` be a closed connected subgroup of `G`, `M` not 1, that does not contain `Z_2(G)`. Then there is `v` in the Lie algebra of `Z_2(G)` such that `F(z) = exp(log(2+|z|) v) z` is a quasi-isometry of `G` with the following property: for all `g`, `h` in `G`, the set `F(gM)` does not lie in a bounded neighbourhood of `hM`.

**Examples.**

- *Class 2.* Here `Z_2(G) = G`. So for every closed connected subgroup other than 1 and `G` there is a quasi-isometry that loses all its cosets. Nothing is kept.
- *Unipotent upper triangular `n x n` matrices, `n >= 3`.* A kept subgroup contains the three entries in the upper right corner, at the places `(1,n-1)`, `(1,n)`, `(2,n)`.
- *Finitely generated groups.* Let `S` be an infinite subgroup of a finitely generated torsion-free nilpotent group. If every quasi-isometry keeps the cosets of `S`, then `S` contains a subgroup of finite index of the second centre. (Let the group be a lattice `D` in its Malcev completion `G`. `S` is a lattice in a closed connected subgroup `M` of `G`, and for every `d` in `D` the cosets `dS` and `dM` have the same finite Hausdorff distance as `S` and `M`. So the map `F` of the theorem, followed by a nearest point map `G -> D`, loses every coset of `S` if `M` does not contain `Z_2(G)`. If `M` contains `Z_2(G)`, then `S` meets `Z_2(D) = D ∩ Z_2(G)` in a subgroup of finite index.)

**The other direction.** For groups whose asymptotic cone is stiff in every layer, a nontrivial closed connected subgroup is kept if and only if it contains the second centre and is kept by all automorphisms: see `stiff-cone-qi-are-affine-modulo-second-centre`. The second centre alone is not enough. In the model filiform group, with the brackets `[X,Y_i] = Y_(i+1)` for `1 <= i < s` and `s >= 3`, the second centre is spanned by `Y_(s-1)` and `Y_s`. The normal subgroup spanned by `X, Y_2, ..., Y_s` contains it, but it is lost, already by the automorphism `X -> X + Y_1`, `Y_i -> Y_i`, and also by a quasi-isometry that moves the first layer by a logarithm (Section 4 of the route). We do not know whether, for flexible cones, a subgroup can contain the second centre, be kept by all automorphisms, and still be lost.

**Relation to earlier results.** X. Xie (https://arxiv.org/abs/1308.3034v2, Question 4.2) asked whether all terms of the lower central series are kept if the cone has no Heisenberg factor. The answer no is in `nilpotent-qi-may-lose-fibres-logarithmically`; there `v` is in the last but one term of the lower central series, which lies in the second centre. The present theorem uses the same map. For the centre of the Heisenberg group Xie proved already that its cosets are not kept (Lemma 3.2 there). His map is even biLipschitz for the Carnot metric, but it sends each single coset to within a finite distance of a coset; the maps here are only quasi-isometries, and they lose every single coset. Xie also notes that the answer to his Question 4.2 is negative if there is a Heisenberg factor.

**What we searched.** 16 December 2026: this graph, by page names and index; two more web searches for quasi-isometries of nilpotent groups together with cosets, centre, second centre and upper central series, after the nineteen named in the page just quoted. A referee made eight more. We found no such statement. MathSciNet and zbMATH were not searched.
