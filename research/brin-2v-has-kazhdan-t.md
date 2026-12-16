---
rg: 2
id: brin-2v-has-kazhdan-t
kind: claim
title: "Ordinary Brin 2V has Kazhdan property (T)"
artifacts:
  - research/artifacts/problem-papers/rigidity.tex
  - research/artifacts/problem-papers/rigidity.pdf
  - research/artifacts/two-tapes-branches/kazhdan-angle.md
---

**Status (2026-12-16).** Proved in Lean 4, and by a written proof that several AI agents checked, one of them blind. No human expert has checked either.

**The Lean proof** states that `2V` has a finite Kazhdan set with a positive constant, for all unitary representations on complex Hilbert spaces (`Brin2vKazhdan.hasPropertyT_brinTwoV`). It imports only Mathlib, assumes nothing from the literature, has no `sorry` outside the separate statement file, and uses the axioms `propext`, `Classical.choice` and `Quot.sound`.
It is on branch `palomar/brin-2v-kazhdan`, commit [`754ea567e`](https://github.com/SauersML/group-approximation/tree/754ea567e5ed675a5344fc78f577714995179ccc) ([build](https://github.com/SauersML/group-approximation/actions/runs/49733511591)). The bound by the energy stated below is `exists_invariant_near_unitary` there. It does not use that `2V` is simple; see `brin-2v-generated-by-short-swaps`.

**Earlier answers.** Searches on 15 and 16 December 2026 (arXiv, Zenodo, the web, papers citing the source) found none. zbMATH and MathSciNet were not searched.

**Statement.** Let `P` be a finite generating set of the Brin group `2V`. There is a constant `c`, depending only on `P`, such that in every unitary representation of `2V` the distance from a vector `v` to the invariant vectors is at most `c` times the energy
`E(v) = (sum over s in P of |sv - v|^2)^(1/2)`. In particular `2V` has property (T).

This would answer Question 1.3 of Sauer and Schesler, arXiv:2610.09524v2, who prove property (T) of `nV` for all large `n`. It is separate from the results here on approximate actions of `2V`.

**The proof.** The main route is `two-tapes-standalone-rigidity`, the argument of the paper `research/artifacts/problem-papers/rigidity.tex` (Theorem 1). A blind reviewer read all of it and found no gap.

**Older variants, kept as further routes, with what is known about them.**
- `brin-2v-has-kazhdan-t-proof`: the first version, with word costs that are exponential in the depth. No review of its own. The case `n = 2` of the reviewed proof `brin-all-finite-tapes-kazhdan-proof` follows the same plan.
- `vesper-two-tapes-preprint-kazhdan`: Sections 2 and 6 of the longer draft `vesper.tex`, close to the paper. An internal check is attached to it. No independent review file.
- `brin-2v-kazhdan-by-one-extra-swap`: the note from which the paper grew. No independent review file.
- `brin-2v-has-kazhdan-t-via-squares`: a sum-of-squares version. Not reviewed.
