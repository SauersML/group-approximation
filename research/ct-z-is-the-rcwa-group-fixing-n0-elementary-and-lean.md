---
rg: 2
id: ct-z-is-the-rcwa-group-fixing-n0-elementary-and-lean
kind: route
title: A sign-preserving residue-class-wise affine permutation is piecewise canonical, hence a product of class transpositions; proved in Lean
target: ct-z-is-the-rcwa-group-fixing-the-nonnegative-integers
requires:
  - piecewise-canonical-permutations-are-transposition-products
---

Class transpositions preserve the sign, which gives one inclusion. For the other, steps 1-3 of the proof on the page of the
target show that a residue-class-wise affine permutation that fixes `N_0` setwise is piecewise canonical. By
`piecewise-canonical-permutations-are-transposition-products` it lies in `CT(Z)`. This replaces step 4 there, so neither the k-graph
groupoid nor the theorems of Li and Matui are used.

**Lean.** `GroupApproximation.Kourovka1759.kourovka_17_59` (`GroupApproximation/Kourovka1759/Main.lean`) is the whole target,
with no hypotheses: `CT(Z)` equals the set of residue-class-wise affine `g` with `0 <= n` iff `0 <= g n` for all `n`.
- **Axioms.** The modules were ported to a package of their own (folder `palomar-packages/older/kourovka-17-59`,
  commit 6c523fc3, Lean and Mathlib v4.37.0). GitHub Actions built it without errors and printed
  the axioms of `kourovka_17_59` and `kohl_factorization_conjecture`: both depend on
  `[propext, Classical.choice, Quot.sound]`, so there is no `sorry` (https://github.com/SauersML/group-approximation/actions/runs/49733431839).
  This printout is for the ported copy. For the files on main there is the clean build reported in
  commit 5062fe14035e.
- **Statement.** Two AI agents that did not write the proof compared the formal statement with the printed Problem 17.59 by
  reading, and found it faithful: one read the copy of these definitions in the earlier challenge file on main
  (short-alien), the other the ported package, where the condition reads `g(N_0) = N_0` (a fresh agent started by pal-kit).
  Neither ran Lean or judged the proof.

**Credit.** See the section **Credit** of the target: X. Li (Corollaries D and E) and H. Matui (Theorem 4.16), whose
published theorems give another route, and A. Henriksson, whose preprints prove the main step independently.
