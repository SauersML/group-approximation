---
rg: 2
id: rips-kernel-without-finite-quotients-from-sofic-radical
kind: route
title: "Feed the Rips construction of Belegradek and Osin a hyperbolic group with no sofic quotient"
target: rips-kernel-without-finite-quotients
requires:
  - kazhdan-hyperbolic-group-with-no-sofic-quotient
  - belegradek-osin-rips-construction
---

Let `H` be the group of `kazhdan-hyperbolic-group-with-no-sofic-quotient`: nontrivial, torsion-free, hyperbolic, with property (T), and with no nontrivial sofic quotient. It is not virtually
cyclic, because virtually cyclic groups are sofic. So it is non-elementary. Let `Q` be the Baumslag--Solitar group `BS(2,3)`, which is finitely presented and not residually finite (Baumslag and Solitar, 1962: it is not Hopfian; finitely generated residually finite groups are, by Mal'cev).

By `belegradek-osin-rips-construction` there is an exact sequence `1 -> N -> G -> Q -> 1` with `G` torsion-free and hyperbolic and `N` a quotient of `H`. Every quotient of `N` is a quotient of `H`. So `N` has no
nontrivial sofic quotient, and in particular no nontrivial finite quotient. This is the required sequence. In addition `N` has property (T).

`N` is not trivial. Otherwise `BS(2,3) = <a,t | t a^2 t^{-1} = a^3>` would be hyperbolic. In a hyperbolic group the stable translation length `l` is invariant under conjugation, satisfies `l(a^k) = |k| l(a)`,
and is positive on elements of infinite order. The relation gives `2 l(a) = 3 l(a)`, but `a` has infinite order in `BS(2,3)`.

**What this does and does not give.** It settles existence. It gives no independent construction: the first required claim already contains a hyperbolic group that is not residually finite (OpenAI; Sandhu and Thom). So this must not be counted as
separate evidence for `non-residually-finite-hyperbolic-group`.

**Credit.** Feeding a hyperbolic group without finite quotients into this construction is a remark of Belegradek and Osin (first arXiv version of math/0605553), and it is used in the proof of Theorem 9.6 of Bridson and Wilton, arXiv:1401.2273.
