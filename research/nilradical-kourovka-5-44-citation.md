---
rg: 2
id: nilradical-kourovka-5-44-citation
kind: route
title: Import Nilradical's answer to Kourovka 5.44 (Lean proof recorded by them)
target: nilradical-kourovka-5-44
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K544.answer` in `Kourovka/Problem544/K544/Theorem.lean`, github.com/alunik/kourovka-lean at commit `052b8f6d86626f152580e437ca15ba5ca5cd2004`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/37acb877dae6f84db20359aae7f7ae62615d860a/Kourovka/Problem544/verification.json) (13 December 2026, Lean 4.36.0-rc1) reports a clean build, the comparison of the statement, the Lean kernel checks, Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with its definitions. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** A variety is given in Lean by its set of laws in the free group of countable rank, so the join becomes an intersection. `answer` is the negation of the question for all such sets and all families; the sentence in brackets is the theorem `removable` in the same file.
