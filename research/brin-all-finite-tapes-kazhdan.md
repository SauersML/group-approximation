---
rg: 2
id: brin-all-finite-tapes-kazhdan
kind: claim
title: "All finite Brin groups nV with n at least two are Kazhdan"
artifacts:
  - GroupApproximation/BrinKazhdan/PropertyT.lean
  - GroupApproximation/BrinKazhdan/Defs.lean
  - GroupApproximation/BrinKazhdan/Patterns.lean
  - papers/brin-2v-property-t/brin-2v-property-t.tex
  - papers/brin-2v-property-t/brin-2v-property-t.pdf
  - research/artifacts/problem-papers/rigidity.tex
  - research/artifacts/problem-papers/brin-line-by-line.md
  - research/artifacts/two-tapes-branches/propagate-T.md
---

**Status (2026-12-16).** Proved in Lean 4 for every `n >= 2`, and by a written proof in which three independent reviews by AI agents found no gap. No human expert has reviewed this.

**Statement.** For each finite number of tapes `n` at least two, the ordinary Brin group `nV` has property (T). No uniformity in `n` is asserted. For all sufficiently large `n` this is Theorem 1.1 of Sauer and Schesler, arXiv:2610.09524v2; for `n = 2` it is their Question 1.3.

**Who asked.** The earliest print that we found is M. C. B. Zaremsky's list *Some open problems*, Section 2, Problem 7, for all `nV` with `n >= 2`: "Do the Brin–Thompson groups nV (n ≥ 2) have the Haagerup property? Or Property (T)?" ([copy of October 2025](https://web.archive.org/web/20251227150449/https://zaremsky.github.io/open_problems.pdf)). By its own words the list was made on 15 June 2023 and later problems carry a date; this one carries none. Others who asked for `n = 2` are named in `brin-2v-has-kazhdan-t`.

**The Lean proof** is the route `brin-all-finite-tapes-kazhdan-lean-proof`. The theorem is `GroupApproximation.BrinKazhdan.hasPropertyT_brinV (n : ℕ) (hn : 2 ≤ n) : HasPropertyT (brinV n)`. It assumes nothing from the literature, has no `sorry`, and uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
Two theorems compare the definition with others. `mem_brinV_iff_patterns` says that `brinV n` consists exactly of the maps given by two numbered patterns, which is Brin's own definition. `mem_brinV_one_iff` and `mem_brinV_two_iff` identify `brinV 1` with Thompson's group `V` and `brinV 2` with the `2V` used elsewhere here. An AI agent who did not write the files compared the definitions with the texts of Brin and of Sauer and Schesler.

**The written proof** is the route `brin-all-finite-tapes-kazhdan-proof`, with the reviews in its review file. A second write-up is the section "More coordinates" of `research/artifacts/problem-papers/rigidity.tex`; a further AI agent, which had seen no other review or note, read it together with the proof for `2V` and found no gap (`research-reviews/two-tapes-standalone-rigidity.md`).
A shorter text of both proofs is the paper `papers/brin-2v-property-t/brin-2v-property-t.pdf`, where Section 6 lists what changes for `n >= 3`; two AI agents went through it and found no gap. A comparison with the theorem of Sauer and Schesler, statement by statement, is in `research/artifacts/problem-papers/brin-line-by-line.md`.

**Earlier answers.** Searches on 15 and 16 December 2026 (arXiv, zbMATH, records on Zenodo, the web, papers citing the sources) found none for `n = 2` and none for all `n >= 2`. MathSciNet and Google Scholar were not searched.
