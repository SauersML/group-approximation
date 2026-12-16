---
rg: 2
id: weakly-sofic-not-sofic-proof
kind: route
title: Combine Glebsky's weak-soficity permanence with the Kun--Thom wreath
target: weakly-sofic-not-sofic
requires: [kun-thom-nonsofic-wreath]
---

Two verified primary sources compose.

**Permanence.** Glebsky, *Extensions of a residually finite group by a
weakly sofic group are weakly sofic*, Rev. Mat. Iberoam. 39 (2023), no. 3,
1097--1104, doi:10.4171/RMI/1368 (open access; read from the published PDF):

> **Theorem 1.1.** Let `H` be a normal subgroup of a group `K`.  If `H` is
> weakly sofic and `G=K/H` is residually finite, then `K` is weakly sofic.

The paper states the corollary explicitly: "In particular,
residually-finite-by-residually-finite extensions are weakly sofic."  See
also the earlier preprint arXiv:1910.08631, *Extension of a residually
finite group by a residually finite group is weakly sofic*.

**Application.** Take `W=(directSum_(G/Gamma) Z/2Z) semidirect G` for the
Kun--Thom pair.  Put `H=directSum_(G/Gamma) Z/2Z`, so `W/H = G`.

- `H` is a restricted direct sum of finite groups, hence residually finite,
  hence sofic, hence weakly sofic.
- `G=EL_r(R) semidirect SL_d(Z)` is residually finite by Kun--Thom
  Theorem E.

Glebsky's Theorem 1.1 therefore makes `W` weakly sofic.  Kun--Thom
Theorem A makes `W` nonsofic.  Hence weak soficity does not imply
soficity.  End proof.

## Credit

This deduction is stated in Fournier-Facio, arXiv:2608.02025v2 (14 August 2026), Remark 1.4, for the Kun--Thom wreath products and
with a reference to Glebsky: "This also shows that there are weakly sofic groups that are not sofic". The details are written out here.
Version 1 of that paper (3 August 2026) does not have the remark. An earlier text of this section, which said that the deduction was in no
paper, was wrong and is replaced (2026-12-15).
