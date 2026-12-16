---
rg: 2
id: hill-extensions-over-sp10z-are-nonsofic-proof
kind: route
title: Hill's extensions over Sp(2g,Z) are not residually finite, so they are not sofic
target: hill-extensions-over-sp10z-are-nonsofic
requires:
  - hill-arithmetic-groups-have-persistent-extensions
  - finite-by-sp10z-lattice-sofic-iff-rf
---

**Existence.** `hill-arithmetic-groups-have-persistent-extensions` with `G = Sp_2g` over `Q`, which is simple, simply connected, of positive real rank, with trivial congruence kernel for `g >= 2` (Bass, Milnor and Serre), and `Gamma = Sp(2g,Z)`.

**Item 1.** `Upsilon` is finitely presented and has property (T), as a finite-index subgroup of `Sp(2g,Z)`, `g >= 2`. Both properties pass to extensions with finite kernel. `E` is not residually finite, because a nontrivial element of `Z/n` lies in every subgroup of finite index. By `finite-by-sp10z-lattice-sofic-iff-rf` it is not sofic.

**Item 2.** Let `f : E -> S` be a homomorphism to a sofic group; replace `S` by `f(E)`. Let `A = Z/n` and `B` the intersection of `A` and `ker f`. The kernel of `E -> Upsilon x S` is `B`. `Upsilon` is residually finite, so `Upsilon x S` is sofic, and so is `E/B`. It has the finite normal subgroup `A/B` with quotient `Upsilon`. By `finite-by-sp10z-lattice-sofic-iff-rf` it is residually finite. Every finite-index subgroup of `E/B` contains `A/B`, because its preimage in `E` contains `A`. So `A = B`. So `f` factors through `Upsilon`, which is residually finite, hence sofic. QED
