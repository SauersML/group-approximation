---
rg: 2
id: torsion-free-corner-quotients-are-lef
kind: claim
title: "The Burton--Juschenko groups, hyperlinear and not sofic, need torsion: in their family, a torsion-free center makes the group locally embeddable in finite groups"
distinct_from:
  central-cyclic-quotient-can-destroy-soficity: "that gives a nonsofic group in this family, whose center has torsion; this shows that torsion in the center is necessary"
  fc-central-quotients-of-rf-groups-are-mf-with-traces: "that gives unitary models for all groups in this family; this gives finite models when the center has no torsion"
  burton-juschenko-criterion-survives-finite-kernels: "that divides a nonsofic group by a finite normal subgroup and it stays nonsofic; this is about groups in the family without central torsion, which are sofic"
---

**In plain words.** Burton and Juschenko (arXiv:2612.02968) found the first groups that are hyperlinear and not sofic. They are matrix groups in which one divides by a group of corner entries, for example by the integers inside `Z[1/2]`. The center that is left, `Z[1/2]/Z`, consists of elements of finite order, and their proof uses an element of order 2. One can ask
whether a clever choice of ring and subgroup gives such a group without elements of finite order. **It does not.** As soon as the center that is left has no torsion, finite groups imitate the group perfectly on every finite piece.

**Setting.** Let `R` be a commutative ring with `1` and `u` an integer `n x n` matrix with `u^2 = 0` whose entries have greatest common divisor `1`, for example the matrix unit `E_1n`. Let `E` be a countable group of invertible `n x n` matrices over `R` that commute with `u`. Then `T = {t in R : 1 + tu in E}` is a subgroup of `(R,+)`, and for each subgroup `B` of `T` the elements `1 + bu`, `b` in `B`,
form a central subgroup `C_B` of `E`.

**Theorem.** If `T/B` is torsion-free, then `E/C_B` is locally embeddable in finite groups. In particular it is sofic.

**Corollary.** A group `E/C_B` that is not sofic contains a central element of finite order other than `1`. So no torsion-free group in this family is a hyperlinear group that is not sofic.

**The family contains all examples of Burton and Juschenko:** `K_0(Z[1/l])/z(Z)` for all primes `l` (their Theorem A and Remark 2.3), and the rational Jacobi groups modulo the integers in the center (Theorem C). It also contains the groups `K_0(R)/z(B)` for every countable commutative ring `R` and every subgroup `B` of `R`.

DERIVATION
torsion-free-corner-quotients-are-lef-proof

**What it does not say.** Nothing about central quotients of residually finite groups that are not of this matrix form, and nothing about other sources of groups that are hyperlinear and not sofic. The open question is `torsion-free-hyperlinear-nonsofic-group`.

**What was searched.** This repository and two web searches on 16 December 2026. We found no earlier statement. The preprint of Burton and Juschenko does not discuss torsion-free examples. The proof is short and uses standard facts on commutative rings.
