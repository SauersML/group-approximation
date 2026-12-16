---
rg: 2
id: weakly-branch-groups-have-zero-rank-gradient
kind: claim
title: Finitely generated weakly branch groups have rank gradient zero along every normal chain with trivial intersection
distinct_from:
  micro-supported-groups-have-fixed-price-one: that is the fixed price statement for all micro-supported groups; this is its consequence for the number of generators of finite-index subgroups of weakly branch groups.
---

Let `T` be a rooted tree in which every vertex has finitely many and at least two children, and let `G ≤ Aut(T)` be a
finitely generated group whose rigid vertex stabilizers `Rist_G(v)` are all nontrivial (for example, a finitely
generated weakly branch group). Let `G = G_0 ≥ G_1 ≥ ...` be finite-index normal subgroups of `G` with trivial
intersection. Then `(d(G_n) - 1) / [G : G_n] → 0`, where `d` is the minimal number of generators.

In particular the level stabilizers satisfy `d(St_G(n)) = o([G : St_G(n)])`. Amenability of `G` is not assumed; for
amenable `G` the statement is already known.

**Earlier work (checked 2026-12-15).** R. Grigorchuk, *Some topics in the dynamics of group actions on rooted trees* (Proc. Steklov
Inst. Math. 273 (2011), <https://people.tamu.edu/~grigorch/publications/freevsnonfree.pdf>), Theorem 11.13, shows that the infimum of the
costs of the free actions of a branch group is 1. The conclusion here needs cost 1 for every free action. By Abert and Toth,
<https://arxiv.org/abs/1710.10431>, Theorem 4, fixed price one gives rank gradient zero along every Farber sequence, not only along
normal chains. A short web search did not find the statement for weakly branch groups. No priority is claimed.

Route: `weakly-branch-groups-zero-rank-gradient-proof`.
