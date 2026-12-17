---
rg: 2
id: non-mf-via-characteristic-classes-on-one-finite-complex
kind: route
title: "Dead. Let a rational characteristic class in degree four or higher, on one finite complex, forbid every matrix model in which a central element is a nontrivial scalar"
target: nonhyperlinear-property-t-free-explicit-mf-witness
requires:
  - fixed-complex-forbids-flat-looking-twisted-bundles
---

**This road is closed**, in the form where the complex is chosen before the size of the matrices. The obstacle is a theorem: `fixed-complex-carries-flat-looking-twisted-bundles`.

**The idea.** Winding numbers in degree two can't prove that a group is not MF, because they cancel when a model is added to its complex conjugate (`mf-radical-is-blind-to-degree-two-windings`). The second Chern class doesn't cancel. So for a central extension of `Γ` by a finite cyclic group, a class in degree four or higher might exclude every model in which the central generator is a nontrivial scalar.

**How far it got.** The part of the Chern character in degree four is doubled, not cancelled, when a model is added to its complex conjugate. But surviving isn't enough: something must first force the class to be nonzero.

**Where it dies.** Nothing forces it. Over every finite complex, for every twist, and for a suitable size of the matrices, there is a twisted bundle whose rational characteristic classes are those of a flat one.

**What is not closed.**
- *A complex that grows with the size of the matrices.*
- *Sizes, if the bound is special to one group.* Topology never forces the class, divided by the size of the matrices, away from its flat value. So a general bound of the class by the errors gives no contradiction. A sharper bound for the near-representations of one group might: for winding numbers of `Sp_4(Z)` see `sp4-quasirep-winding-ratio-has-a-deficit`, which is open.
