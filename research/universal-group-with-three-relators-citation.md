---
rg: 2
id: universal-group-with-three-relators-citation
kind: route
title: "Import Ren's four theorems on small presentations (Lean proof registered at Palomar, not run by us)"
target: universal-group-with-three-relators
requires: []
---
Citation import, at statement level. This route is as reliable as its source: a formal proof that we have not run.

**Source.** Registry entry PALOMAR-2026-11-05-000002, github.com/32805433/Small-Groups at commit `4a302a9ce13b5aa39f1db413df511be39df4ef31`, statements in `SmallPresentationStatements.lean`, proofs in `SmallPresentation.lean`. The entry records a successful run of Lean and of two further proof checkers on 5 November 2026. It permits the axioms `propext`, `Classical.choice`, `Quot.sound`. The statement file carries `sorry` as a placeholder in each theorem, and its header says so; the entry records the file with the proofs.

**From the Lean statements to the claim.** `FP n m` is a list of `m` relator words in `n` generators, and `P.Group` is the presented group. `IsUniversal G` says that for all `n`, `m` and every `Q : FP n m` there is an injective homomorphism from `Q.Group` to `G`.

1. `exists_two_three_universal_with_abelianization_Z` is point 1.
2. `exists_two_four_universal_adian_rabin_family` is point 2: the relators are computable from the index, and the set of indices with trivial group is not computable.
3. `exists_torsion_free_two_four_with_abelianization` is point 3. Torsion-free is Mathlib's `IsMulTorsionFree`; the claim uses only that then no nontrivial element has finite order.
4. `exists_torsion_free_two_five_adian_rabin_family` is point 4.
