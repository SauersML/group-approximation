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
