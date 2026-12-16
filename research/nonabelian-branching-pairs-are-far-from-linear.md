---
rg: 2
id: nonabelian-branching-pairs-are-far-from-linear
kind: claim
title: "A group with a nonabelian branching pair contains a free group and is not residually finite, whether or not property (T) holds"
distinct_from:
  branching-kazhdan-pairs-are-not-hyperlinear: "That needs property (T) of the pair and excludes tracial models; this is elementary, needs no property (T), and says to which groups that criterion can never apply."
  branching-pair-hypotheses-are-sharp: "That removes hypotheses one at a time; this lists consequences of the incidences alone."
---

Let `(A,D)` be a branching pair in a group `G`, as defined in `branching-kazhdan-pairs-are-not-hyperlinear` (two subgroups that commute
elementwise, with a triangle in `X` and an element of `Y`). Property (T) is not assumed. Suppose that `A` is not abelian. Then `D` is
not abelian, and the following hold.

1. `G` contains a nonabelian free group.
2. There are `g_0, g_1, g_2, …` in `G` such that `g_i D g_i^(-1)` and `g_j D g_j^(-1)` commute for all `i ≠ j`.
3. Every homomorphism from `G` to a group with the minimal condition on centralizers kills `[A,A]` and `[D,D]`. This holds for every
   linear group over a field, in particular for `U(d)` and for finite groups. So `G` is not residually finite, and not residually
   linear.
4. If `A` and `D` are finitely generated, `G` is not LEF. More generally, `G` is not locally embeddable into the class of groups with the
   minimal condition on centralizers.
5. If some `s in D` has no power `s^m`, `m ≥ 1`, in the centre of `D`, then `G` contains a free abelian group of infinite rank. So the
   cohomological dimension of `G` is infinite.

**Where the criterion is silent.** Kazhdan groups are finitely generated. So `branching-kazhdan-pairs-are-not-hyperlinear` can never give a nonsofic group among: torsion groups; groups
without nonabelian free subgroups, such as amenable groups; residually finite groups; linear groups; LEF groups; subgroups of groups with the minimal condition on centralizers, such as
torsion-free hyperbolic groups. (Amenable, residually finite, linear and LEF groups are known to be sofic, so there this is a consistency check.) In a group of finite cohomological dimension it could apply only when every element of `D` has a central power.
For groups with the Haagerup property, such as Thompson's `V`, see `branching-pair-hypotheses-are-sharp`.
