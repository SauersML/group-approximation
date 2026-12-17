---
rg: 2
id: piecewise-canonical-is-transposition-product-proof
kind: route
title: Tree rewriting proves that piecewise-canonical permutations are products of class transpositions; the case of CT(Z) is also proved in Lean
target: piecewise-canonical-permutations-are-transposition-products
requires: []
---

The proof is written out on the page of the target, Lemmas 1-7 and "Proof of the theorem". It is elementary: the Chinese
remainder theorem, the cocycle identity for canonical maps, and a count of splittings by type.

**Lean.** `GroupApproximation/Kourovka1759/` on main (11 modules, Mathlib only) proves the case of all moduli.
- `mem_ct_of_isPC` (`Main.lean`): every piecewise-canonical permutation lies in `CT(Z)`. There "piecewise canonical" means
  canonical on every class of one modulus `L`. This is the definition of the target after refining the first partition to
  the classes mod a common multiple of its moduli, since the restriction of a canonical map to a smaller class is canonical.
- `ct_le_pc` (`PC.lean`): the easy inclusion.
- **Axioms.** The modules were ported to a package of their own (folder `palomar-packages/older/kourovka-17-59`,
  commit 6c523fc3, Lean and Mathlib v4.37.0). GitHub Actions built it without errors and printed
  the axioms of `kourovka_17_59` and `kohl_factorization_conjecture`: both depend on
  `[propext, Classical.choice, Quot.sound]`, so there is no `sorry` (https://github.com/SauersML/group-approximation/actions/runs/49733431839).
  This printout is for the ported copy. For the files on main there is the clean build reported in
  commit 5062fe14035e.

**Not in Lean.** The version with `P'`-smooth moduli, `PC_P = CT_P(Z)`. It rests on the written proof and on the referee
report on the page of the target (ref-k1761, 2026-09-19), which covers it.

**Credit.** See the paragraph **Credit** of the target: A. Henriksson's independent proofs, and the published theorems of
X. Li (arXiv:2209.08087, Corollaries D and E) and H. Matui (arXiv:1210.5800, Theorem 4.16), which give another route.
