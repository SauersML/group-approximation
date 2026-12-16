---
rg: 2
id: weak-mf-does-not-imply-sofic-via-lean-double
kind: route
title: Combine the symmetric-double MF theorem with the explicit double whose nonsoficity is proved in Lean
target: weak-mf-does-not-imply-sofic
requires: [symmetric-double-weak-mf, explicit-double-over-f2-is-nonsofic-in-lean]
---

Let `D = G *_Gamma G` be the double of `explicit-double-over-f2-is-nonsofic-in-lean`. It is finitely generated and not sofic. The group `G` is countable and residually finite, so `D` is operator MF by `symmetric-double-weak-mf`.

This route does not use the preprint of Kun and Thom. The written proof of the theorem on doubles rests on a theorem of Shulman, https://arxiv.org/abs/2603.13564. A Lean proof of the same statement is on `main` (`isOperatorMF_symmetricDouble_of_residuallyFinite` in `GroupApproximation/Manuscript/NonMFNotes/Full/ExactResidualMF/Endpoint.lean`); no finished build of it is recorded here.
