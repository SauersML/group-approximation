---
rg: 2
id: nilradical-kourovka-21-40-citation
kind: route
title: Import Nilradical's answer to Kourovka 21.40 (Lean proof recorded by them)
target: nilradical-kourovka-21-40
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Kourovka.P21_40.notebookStatement` in `Kourovka/Problems/P21_40/Solution.lean`, github.com/alunik/kourovka-lean at commit `5a6b2c18e326b7b0281f00b64cade629acbfe1f5`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/5a6b2c18e326b7b0281f00b64cade629acbfe1f5/docs/nilradical-v0-verification/README.md) (16 September 2026, strict check of Nilradical v0) reports fresh compilation, a comparison with a frozen statement, the Lean kernel, Nanoda, and only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read their problem page and proof sketch in the repository and the final Lean statements with their definitions. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `HasFiniteAutomorphismOrbits G` says that the set of orbits of `MulAut G` on `G` is finite. `structural_theorem` has exactly points 1 and 2, with finiteness of the index stated separately; `notebookStatement` is the consequence that `G` has a soluble subgroup of finite index, for every `n`. Both are in the same file, and the verification record lists six endpoints for this problem.
