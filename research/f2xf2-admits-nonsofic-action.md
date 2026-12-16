---
rg: 2
id: f2xf2-admits-nonsofic-action
kind: claim
title: F2 x F2 has an essentially free p.m.p. action that is not sofic
distinct_from:
  f2xf2-in-paunescu-class: that is the negation
  kun-thom-free-nonsofic-action: that is a nonsofic action of a Kazhdan group through a Kazhdan subgroup; this asks for one of a Haagerup group, which has no infinite Kazhdan subgroup
  mixing-free-nonsofic-action-of-sofic-group: that asks for a mixing nonsofic action of some sofic group; this fixes the group F2 x F2 and asks for any free nonsofic action
---

**OPEN.** `F_2 × F_2` admits an essentially free p.m.p. action that is not sofic
(Păunescu Definition 1.4). Since `F_2 × F_2` is residually finite, this would be a
nonsofic action of a sofic group with the Haagerup property.

## Attempts

* **Kun--Thom Theorem C.** Needs an infinite Kazhdan subgroup. `F_2 × F_2` has
  the Haagerup property, which passes to subgroups and excludes infinite Kazhdan
  groups. Co-induction from a subgroup needs a subgroup outside `𝒮`, and every
  subgroup is again Haagerup. Dies.
* **From a nonsofic lattice in a product of trees.** Live and conditional:
  `f2xf2-nonsofic-action-from-radu-lattice-nonsofic`. Any nonsofic cocompact
  lattice in `Aut(T_p) × Aut(T_q)` works, by
  `product-tree-lattices-in-paunescu-class-iff-f2xf2`.
* **From any group measure equivalent to `F_2 × F_2` outside `𝒮`.** By
  `paunescu-class-is-measure-equivalence-invariant` one such group suffices, sofic
  or not, with the explicit transfer recorded there.
* **Mixing version (ex-tree-lattice-mixing, 2026-09-13).** `f2xf2-admits-mixing-nonsofic-action`
  implies this claim (`f2xf2-nonsofic-action-from-mixing-nonsofic-action`). It follows from
  `nonsofic-infinitely-transitive-tree-lattice`, but not from Radu's lattice as an induced
  action (`radu-lattice-induced-actions-are-never-mixing`).
* **From one group that is not left-right sofic (ga-actions, 2026-12-15).** Live. If a countable group `Q` is not left-right sofic, the
  generalized Bernoulli shift of `F × F'` over `Q` is not sofic, by `sofic-bernoulli-shift-forces-sofic-set-action`, and co-induction gives
  a nonsofic action of `F_2 × F_2`. No such `Q` is known; candidates are in `every-countable-group-is-left-right-sofic`.
* **The Lean counterexample for commuting actions.** Does not apply. `commuting-sofic-actions-need-not-combine` uses a Kazhdan group, and
  its action becomes sofic when it is pulled back to a product of free groups (see the attempts of
  `product-of-free-groups-set-actions-are-sofic`).
