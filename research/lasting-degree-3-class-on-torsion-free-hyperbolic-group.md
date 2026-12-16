---
rg: 2
id: lasting-degree-3-class-on-torsion-free-hyperbolic-group
kind: claim
title: Some torsion-free hyperbolic group has, for every prime p, a mod p class of degree three that no finite-index subgroup kills
distinct_from:
  persistent-degree-two-class-on-hyperbolic-group: that asks for a class of degree two on a residually finite hyperbolic group; this is a class of degree three on a group that is not residually finite.
  every-hyperbolic-group-is-good: that is refuted by a group that is not virtually torsion-free; this is a torsion-free group and a class of degree three with trivial coefficients.
---

**ESTABLISHED (2026-12-16)** by `lasting-degree-3-class-via-non-residually-finite-group`. The main input is the theorem of OpenAI that some torsion-free hyperbolic group is not residually finite (`torsion-free-non-residually-finite-hyperbolic-group`).

**In plain words.** A class in the cohomology of a group with finite coefficients often becomes zero when one passes to a smaller subgroup of finite index. Here is a group without torsion, negatively curved, where one class of degree three never
becomes zero.

**Statement.** There is a torsion-free word-hyperbolic group `H` such that for every prime `p` there is a class `x` in `H^3(H; F_p)`, with trivial action, whose restriction to `W` is not zero for every subgroup `W` of finite index in `H`.

**What it gives us.**
- `torsion-free-hyperbolic-mod-p-classes-die-virtually` is false.
- `H` is not good in the sense of Serre (`good-groups-have-no-persistent-finite-cohomology`), although it has no torsion.

**What it does not give.** `H` is not residually finite. Whether a residually finite hyperbolic group can carry such a class is not decided here; for degree two this is `persistent-degree-two-class-on-hyperbolic-group`.
