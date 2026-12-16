---
rg: 2
id: hill-extensions-over-sl6z-are-nonsofic-proof
kind: route
title: Hill's extensions are not residually finite, so they are not sofic
target: hill-extensions-over-sl6z-are-nonsofic
requires:
  - hill-arithmetic-groups-have-persistent-extensions
  - finite-by-sl6z-lattice-sofic-iff-rf
  - op-finite-extension-sofic-iff-section-action-sofic
---

**Existence.** `hill-arithmetic-groups-have-persistent-extensions` with `G = SL_d`, `Gamma = SL(d,Z)`.

**Item 1.** `Upsilon` is finitely presented and has property (T), as a finite-index subgroup of `SL(d,Z)`, `d >= 3`. Both properties pass to extensions with finite kernel. `E` is not residually finite, because a nontrivial element of `Z/n` lies in every subgroup of finite index. By `finite-by-sl6z-lattice-sofic-iff-rf` it is not sofic.

**Item 2.** Let `f : E -> S` be a homomorphism to a sofic group; replace `S` by `f(E)`. Let `A = Z/n` and `B` the intersection of `A` and `ker f`. The group `E/B` embeds into `Upsilon x S` by the projection and `f`: an element of the kernel of this map comes from `A` and from `ker f`. `Upsilon` is residually finite, so `Upsilon x S` is sofic, and so is `E/B`. It has the finite normal subgroup `A/B` with quotient `Upsilon`. By `finite-by-sl6z-lattice-sofic-iff-rf` it is residually finite. The preimage in `E` of a finite-index subgroup of `E/B` has finite index in `E` and contains `A`. So `A/B` lies in every finite-index subgroup of `E/B`, and `A = B`. As `Upsilon` is sofic, it is the largest sofic quotient.

**Item 3.** `E` is countably infinite and `|Z/n| = n >= 2`, so `op-finite-extension-sofic-iff-section-action-sofic` applies to `W = E` and `N = Z/n`. Write a section as `s(q) = t(q) f(q)` with `f(q) in Z/n`. Then

`(t(h).s)(q) = t(h) s(h^(-1)q) = t(h) t(h^(-1)q) f(h^(-1)q) = t(q) c(h, h^(-1)q) f(h^(-1)q)`,

and an element of `Z/n` adds a constant to `f`. So the section action on `Omega/N` is the action in item 3, with the image of the product measure. By that theorem it is sofic only if `E` is. QED
