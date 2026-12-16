---
rg: 2
id: isomorphic-integral-group-rings-in-odd-order-citation
kind: route
title: "Import Theorem A on odd-order groups with isomorphic integral group rings (Lean proof recorded by the Palomar registry, not run by us)"
target: isomorphic-integral-group-rings-in-odd-order
requires: []
---
Citation import, at statement level. This route is as reliable as its source: a formal proof that we have not run.

**Source.** `OddIso.theorem_A` and `OddIso.example_3_53_minimal` in `lean/Challenge.lean` and `lean/Solution.lean`, github.com/diegog-l/oddiso at commit `c7a48a90b12910bffead870e2003bd22c2c8e316`, registered as PALOMAR-2026-12-09-000028, version 1. By the source the proofs use only `propext`, `Classical.choice` and `Quot.sound`.

**From the Lean statements to the claim.** The statement file imports only Mathlib and has no definitions of its own. The integral group ring of `G` is `MonoidAlgebra ℤ G`. "Isomorphic" is a ring isomorphism for the group rings and a group isomorphism for the groups. The order is `Nat.card G`; it is not zero, so the groups are finite. "No direct product" says that in every isomorphism of `G` with `H × K` one of `H`, `K` is trivial. `v` is `padicValNat p (q - 1)` and `f` is `orderOf (q : ZMod (p ^ γ))`. `theorem_A` is point 1. `example_3_53_minimal` says that the order in point 1 is at least `3^16 · 53^60`, with equality exactly for `(p, q) = (3, 53)`; this is point 2.
