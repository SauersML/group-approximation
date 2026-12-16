---
rg: 2
id: explicit-double-over-f2-is-nonsofic-in-lean
kind: claim
title: The double of EL_3(F_2[x1^+-1,x2^+-1,x3^+-1]) x| SL_3(Z) along EL_3(F_2[x1,x2,x3]) is finitely generated, surjunctive and not sofic, proved in Lean
distinct_from:
  kt-pair-group-double-is-nonsofic: "That is the theorem of Kun and Thom for all their pairs, cited from a preprint. This is one pair, with a complete Lean proof."
  surjunctive-nonsofic-group-exists: "That is the existence statement about surjunctive groups. This records the explicit group, so that other separations can use it."
  bowen-chapman-witness-is-kt-double-at-q2-r3-d3: "That identifies the group of the Lean files with a double of Kun and Thom. This is the theorem about it."
---

**Status.** Proved in Lean 4 with mathlib; built and checked for axioms at commit `232c77f169` (September 2026). No later full build of it is recorded here. The theorem is `GroupApproximation.SurjunctiveNonsofic.symmetricDouble_fg_surjunctive_not_isSofic`. No unproved hypothesis, and only the axioms `propext`, `Classical.choice` and `Quot.sound`.

Let `F_2` be the field with two elements and

    G = EL_3(F_2[x_1^(+-1), x_2^(+-1), x_3^(+-1)]) x| SL_3(Z),     Gamma = EL_3(F_2[x_1, x_2, x_3]) <= G,

where `SL_3(Z)` acts by monomial substitutions: an integer matrix acts on the exponents of the monomials. (In Lean the acting group is `EL_3(Z)`, which is `SL_3(Z)` because `Z` is Euclidean.)

**Theorem.** The double `D = G *_Gamma G` is finitely generated, surjunctive and not sofic. The group `G` is residually finite.

**Credit.** The group and the proof that it is not sofic are due to G. Kun and A. Thom, *Nonsofic wreath products of residually finite groups*, https://arxiv.org/abs/2608.06222 (Theorems 4.1, A and E, here with `q = 2` and `r = d = 3`). The Lean proof follows their proof of Theorem 4.1 and was written in this project. That the double is surjunctive was proved in this project.

**What it is good for.** Statements of the form "some group with property X is not sofic" that need only this one group do not depend on a preprint for the word "not sofic".
