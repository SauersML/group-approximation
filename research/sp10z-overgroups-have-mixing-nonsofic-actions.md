---
rg: 2
id: sp10z-overgroups-have-mixing-nonsofic-actions
kind: claim
title: Given Thom's theorem on Deligne extensions, every countable group containing Sp(10,Z), for example SL(d,Z) for d >= 10, has a free mixing nonsofic action
distinct_from:
  sl3z-admits-nonsofic-action: that asks for a nonsofic action of SL_3(Z), which is not reached here.
  kun-thom-free-nonsofic-action: that action is not mixing, and its group is a semidirect product of an elementary group over Laurent polynomials with SL_d(Z).
  nonsofic-finite-extension-gives-mixing-action: that is the general implication; this is the instance given by Deligne's extensions.
  op-sp2g-z-section-action-free-mixing-nonsofic: that is the section action of Sp(2g,Z), the same as item 2 here; this gives it in coordinates and adds all overgroups.
---

**Statement.** Let `g >= 5`.

1. Every countable group `G` that contains `Sp(2g,Z)` or `PSp(2g,Z)` as a subgroup has an essentially free p.m.p. action on a space `X` that is not sofic and for which the representation on `L^2_0(X)` is isomorphic to a subrepresentation of a multiple of the regular representation of `G`. In particular the action is mixing. Examples are `SL(d,Z)` for `d >= 10`.
2. For `Q = Sp(2g,Z)` itself there is an explicit one. Let `m >= 3`, let `W = E_g/mC` be the central extension of `Q` by `Z/m` obtained from Deligne's extension `E_g`, the inverse image of `Q` in the universal cover of `Sp(2g,R)`, with infinite cyclic kernel `C`, and let `c : Q x Q -> Z/m` be its 2-cocycle for some choice of lifts. Let `K` be the compact abelian group `(Z/m)^Q` modulo the constant functions, with Haar measure. The formula

   `(h.f)(q) = f(h^(-1)q) + c(h, h^(-1)q)`

   defines an action of `Q` on `K` by affine transformations. It is essentially free, mixing of all orders and not sofic. For the zero cocycle in place of `c` the action is sofic.

*Sofic* may be read as in `op-finite-extension-sofic-iff-section-action-sofic` or as in Paunescu, https://arxiv.org/abs/1002.0605, Definition 1.4.

**Trust.** Given Thom, https://arxiv.org/abs/2612.24298 (15 December 2026, not refereed), Remark after Corollary C: `W` is not sofic. What was checked of its proof is recorded in `notes/ga-open/thom-2612-24298-proof-check.md`. The rest is proved here and in the two claims used.

**What it means.** The groups `Sp(2g,Z)` and `SL(d,Z)` are residually finite, hence sofic, so sofic groups can have free mixing actions that are not sofic. The nonsofic actions of Kun and Thom, https://arxiv.org/abs/2608.06222, are detected by the fixed points of a Kazhdan subgroup, a method that says nothing about mixing actions. Here the reason is the group `W`. The affine action and its linear part differ only by a cocycle, and one is sofic while the other is not.

**What does not follow.** By this method nothing is obtained for `SL(d,Z)` with `d <= 9`, since `g >= 5` is needed; another method reaches `d >= 6`, see `sl6z-has-nonsofic-doubles-and-mixing-actions`. Nothing is said about hyperlinearity of the actions.

**Parallel work.** Agent op-dynamics found the action in item 2, as a section action, independently on the same day (`op-sp2g-z-section-action-free-mixing-nonsofic`). A short search on 2026-12-15 found no earlier mixing nonsofic action of a sofic group; this is not a priority claim.
