---
rg: 2
id: residually-p-by-rf-group-ring-units-weakly-sofic
kind: claim
title: Matrix groups over F_q[W] are weakly sofic when W is an extension of a residually finite group by a residually (finite p)-group, p dividing q
distinct_from:
  free-kernel-extensions-keep-modular-stable-finiteness: that carries stable finiteness of group rings through the same extensions; this gives finite metric models of the matrix groups over those rings.
  weakly-sofic-not-sofic: that is one weakly sofic group that is not sofic; this is a general source of weakly sofic groups, applied to groups that are not linear sofic.
---

Let `p` be a prime, `k` a finite field of characteristic `p`, and `W` a countable group with a normal subgroup `N` such that

- `N` is residually a finite `p`-group: every nontrivial element survives in some finite `p`-group quotient; and
- `W/N` is residually finite.

Then for every `m >= 1` the group `GL_m(k[W])`, and so each of its subgroups, is weakly sofic. More precisely, the
kernel of `GL_m(k[W]) -> GL_m(k[W/N])` is locally embeddable into finite groups, and the image is residually finite.

**Doubles.** Let `G` be a countable residually finite group and `H <= G` any subgroup. Then `W = G *_H G` satisfies the hypotheses
for every `p`, with `N` the kernel of the folding map `W -> G`, which is free. So `GL_m(k[G *_H G])` is weakly sofic for every
finite field `k`.

**Input.** Glebsky, *Extensions of a residually finite group by a weakly sofic group are weakly sofic*, Rev. Mat. Iberoam. 39
(2023), 1097--1104, Theorem 1.1. The rest is elementary.

**Literature check, 2026-12-15.** Four web searches in general terms (weakly sofic groups, units and matrix groups over group
rings, papers citing Glebsky's theorem) found no earlier statement of this theorem. That is not a proof of novelty: MathSciNet
and the full citation list of Glebsky's paper were not checked. Nearest published results:

- Ziman, *On finite approximations of groups and algebras*, Illinois J. Math. (2002), doi 10.1215/ijm/1258130987, Proposition 1: the
  unit group of an algebra over `C` that is locally embeddable into finite-dimensional algebras is LEF. A remark there extends the
  companion theorem on group algebras to every field. This suggests the case where `W` itself is LEF. The case of
  interest here is a `W` that is not LEF.
- Alekseev--Bradford, arXiv:2601.18742, Theorem 6.6: for a sofic action of a weakly sofic group on a set `X`, the finitary linear group
  over a unital ring `R`, extended by that group, is weakly sofic if each `Aut_R(R[Z])`, `Z` finite, is. It takes weak soficity of the
  matrix groups over `R` as a hypothesis.
