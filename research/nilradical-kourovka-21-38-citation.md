---
rg: 2
id: nilradical-kourovka-21-38-citation
kind: route
title: Import Nilradical's answer to Kourovka 21.38 (Lean proof recorded by them)
target: nilradical-kourovka-21-38
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Kourovka.P21_38.notebookStatement` in `Kourovka/Problems/P21_38/Solution.lean`, github.com/alunik/kourovka-lean at commit `5a6b2c18e326b7b0281f00b64cade629acbfe1f5`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/5a6b2c18e326b7b0281f00b64cade629acbfe1f5/docs/nilradical-v0-verification/README.md) (16 September 2026, strict check of Nilradical v0) reports fresh compilation, a comparison with a frozen statement, the Lean kernel, Nanoda, and only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the final Lean statement and the definition of spread. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `HasSpreadAtLeast G k` says that any `k` nontrivial elements have a common `y` that generates `G` together with each of them. `HasSpreadExactlyOne` is this for 1 and not for 2; the property for a larger `k` implies it for 2. `originalQuestion` in the same file adds that `G` is infinite.
