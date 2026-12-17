---
rg: 2
id: fixed-complex-carries-flat-looking-twisted-bundles
kind: claim
title: "Over a finite complex chosen before the size of the matrices, every twist by a class with values in Q/Z has a complex vector bundle whose rational characteristic classes are those of a flat one"
---

**ESTABLISHED.** Proof: `fixed-complex-carries-flat-looking-twisted-bundles-proof`.

**Theorem.** Let `K` be a finite CW complex and `θ` a class in `H^2(K; Q/Z)`. Then there are `n ≥ 1` and a `θ`-twisted complex vector bundle of rank `n` over `K` whose twisted Chern character is `n`, that is, it vanishes in all degrees above 0.

The twisted Chern character is defined in the proof. For a flat twisted bundle of rank `n` it is `n`.

**What it is for.** Let `1 → Z/m → G → Γ → 1` be a central extension and `z` a generator of the kernel. A near-representation of `G` by `n × n` matrices in which `z` is the scalar `e^(2πi/m)` is a near-representation of `Γ` up to phases. Over a fixed finite complex `K` in the classifying space of `Γ` it gives a twisted bundle, once the errors are small. One could hope that no twisted bundle over `K` has the classes that a flat one must have, and so to show that `z` goes to 1 in all models and `G` is not MF. The second Chern class looked promising, because it survives when a model is added to its complex conjugate, while the winding numbers in degree two cancel (`mf-radical-is-blind-to-degree-two-windings`). The theorem says that rational classes alone never give this contradiction, in any degree, for any central extension by a finite cyclic group, as long as `K` is chosen before `n`.

**What it does not cover.**
- *Complexes that grow with the size of the matrices.* The rank `n` of the bundle depends on `K`. If one finite set of group elements and one bound for the errors gave twisted bundles of rank `n` over complexes that grow with `n`, a contradiction is not excluded.
- *Sizes, in one form only.* Small errors force `ch(F)/n` to be close to 1. One could hope that topology forces it to stay away from 1 for a nontrivial twist. On a fixed complex this is closed as well, because the theorem gives a bundle with `ch(F)/n = 1`. What remains is a bound for the near-representations of one special group that is sharper than what holds for bundles, as in `sp4-quasirep-winding-ratio-has-a-deficit`, which is open. The theorem says nothing about how nearly flat its bundle can be.
- *It does not show that a group is MF.*

**Status.** The proof is by two AI agents: one wrote it for classes `θ` that lift to rational classes, the other removed this assumption, and each has checked the other's part. No one else has read this version, and no human expert has. The K-theory in it is standard, and we do not claim that the theorem is new.
