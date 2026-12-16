---
rg: 2
id: burton-juschenko-misses-locally-finite-by-integral
kind: claim
title: The Burton--Juschenko criterion applies to no locally finite extension of a subgroup of GL_n(Z), so it gives no nonsofic action of SL_3(Z) on the dual of a locally finite module
distinct_from:
  burton-juschenko-criterion-survives-finite-kernels: that shows the criterion persists in quotients by finite normal subgroups; this shows that its hypotheses never hold in another class of groups.
  sl3z-admits-nonsofic-action: that is the open existence question; this removes one mechanism from the possible proofs.
---

**The hypotheses of the criterion** (Burton and Juschenko, https://arxiv.org/abs/2612.02968, Theorem B). `P` is a countable group with an infinite finitely
generated subgroup `Gamma` with property (T); `a, b, c, j` lie in the centre of `Gamma`; `abc = j`; `j` has order two; `Y, D` in `P`
normalize `Gamma`; `Y a Y^-1 = b`, `Y b Y^-1 = c`, `Y c Y^-1 = a`, `D a^2 D^-1 = a`, `D b D^-1 = b`.

**Statement.**

(a) Let `P` be a group with a locally finite normal subgroup `N` such that `P/N` is isomorphic to a subgroup of `GL_n(Z)`. Then `P` contains no
elements `a, b, c, j, Y, D` with `a, b, c` commuting, `abc = j`, `j` of order two, `Y a Y^-1 = b`, `Y b Y^-1 = c` and `D a^2 D^-1 = a`. So the criterion applies to no
subgroup of `P`.

(b) Let `G` be a countable group and `N` a countable locally finite abelian group on which `G` acts by automorphisms. If the action of `G` on the compact dual of `N` with Haar
measure is sofic in Paunescu's sense, then `N x| G` is sofic.

**What it means.** By (b), a nonsofic group `N x| SL_3(Z)` with `N` countable, locally finite and abelian would give a nonsofic action of `SL_3(Z)`, on a compact abelian group by
automorphisms. By (a), the Burton--Juschenko criterion, applied to such a group or to one of its subgroups, cannot show that it is nonsofic. Property (T) is not used in (a).

**What does not follow.** Nothing is said about other proofs of nonsoficity, or about whether such a group exists.
