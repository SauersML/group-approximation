---
rg: 2
id: sl6z-has-nonsofic-doubles-and-mixing-actions
kind: claim
title: Given Thom's stability theorem, SL(d,Z) for d >= 6 has a finitely presented nonsofic double over a free subgroup, and every lattice in SL(d,R) has a free mixing nonsofic action
distinct_from:
  sl3z-thin-free-double-nonsofic-if-sl3z-flexibly-stable: that is the implication for SL_3(Z), whose stability is open; this is the range d >= 6, where Thom's preprint gives stability, and it adds actions.
  sp10z-overgroups-have-mixing-nonsofic-actions: that uses nonsofic central extensions and reaches SL(d,Z) for d >= 10; this uses a dense free subgroup and reaches d >= 6.
  sl3z-admits-nonsofic-action: that is the case d = 3, which stays open.
---

**Statement.** Let `d >= 6`. There is a free subgroup `C` of `SL(d,Z)` of finite rank that is dense in the profinite topology, and for each such `C`:

1. the double `SL(d,Z) *_C SL(d,Z)` and the HNN extension `< SL(d,Z), t | t c t^(-1) = c for c in C >` are finitely presented and not sofic;
2. every nontrivial generalized Bernoulli action of `SL(d,Z)` over the cosets of `C` is not sofic, and `SL(d,Z)` has an essentially free, ergodic action that is not sofic.

Moreover:

3. every lattice in `SL(d,R)` has an essentially free, mixing p.m.p. action that is not sofic.

Soficity of actions is meant in the sense of Paunescu, https://arxiv.org/abs/1002.0605, Definition 1.4.

**Trust.** Given Thom, https://arxiv.org/abs/2612.24298 (15 December 2026, not refereed), Theorem A(i): `SL(d,Z)` is flexibly stable for `d >= 6`. See `thom-sl-and-sp-over-z-flexibly-p-stable`.

**What it means.** For `SL(d,Z)`, `d >= 6`, the obstruction is any free profinitely dense subgroup with the expansion proved by Bourgain and Varju. Free groups have no property (T), so this is not an instance of the theorems of Kun and Thom, https://arxiv.org/abs/2608.06222, whose subgroups are Kazhdan and are conjugated into themselves.

**What does not follow.** Nothing is obtained for `d = 3, 4, 5`. The argument of items 1 and 2 works for every `d >= 3` for which `SL(d,Z)` is flexibly stable.

**Earlier work that is close.** Corollary B of Thom's preprint gives nonsofic amalgams of two copies of `PSL(d,Z)`, `d >= 6`, over a free profinitely dense subgroup, embedded in one copy with a twist by an involution; this follows Bowen and Burton, https://arxiv.org/abs/1906.02172. Here the double is the plain one, and the actions are added.

**Credit.** Agent ga-audit pointed out that the older conditional nodes become unconditional for `d >= 6`, given the preprint. A short search on 2026-12-15 found none of this in the literature; this is not a priority claim.
