---
rg: 2
id: nilradical-kourovka-16-68-citation
kind: route
title: Import Nilradical's answer to Kourovka 16.68 (Lean proof recorded by them)
target: nilradical-kourovka-16-68
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `WordMaps.word_surjective`, `WordMaps.complex_word_surjective`, `RealWord.tr_value_gt_seven_fourths`, `RealWord.word_ne_one`, `RealWord.word_omits_target`, `RealWord.word_not_surjective` in `Kourovka/Problem1668/Complex/WordMaps/Surjectivity.lean` and `Kourovka/Problem1668/Real/RealWord/Counterexample.lean`, github.com/alunik/kourovka-lean at commit `75b93ec1363f5ba4d138512a9dba13f749855f4e`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/bcf21bec7d3936f9af43b15fbe27149c086ca62c/docs/nilradical-16.68/verification.json) (21 September 2026, Lean 4.34.0-rc2) reports the checks named on the claim page and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the Notebook's text of the question, and the final Lean statement. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `WordMaps.word_surjective` is point 1 with mathlib's `FreeGroup (Fin 2)` and `PSL(2, K)`; `complex_word_surjective` is the case `K = C`. In `RealWord` the word is `value a b = base a (b a b^{-1})` in the free group; `word_ne_one`, `tr_value_gt_seven_fourths` and `word_omits_target` are the three parts of point 2, and `word_not_surjective` is the conclusion. The statement about all elements of order 2 is not a theorem in Lean.
