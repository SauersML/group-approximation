---
rg: 2
id: nilradical-kourovka-21-44-citation
kind: route
title: Import Nilradical's answer to Kourovka 21.44 (Lean proof recorded by them)
target: nilradical-kourovka-21-44
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Kourovka.P21_44.notebookStatement` in `Kourovka/Problems/P21_44/Solution.lean`, github.com/alunik/kourovka-lean at commit `5a6b2c18e326b7b0281f00b64cade629acbfe1f5`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/5a6b2c18e326b7b0281f00b64cade629acbfe1f5/docs/nilradical-v0-verification/README.md) (16 September 2026, strict check of Nilradical v0) reports fresh compilation, a comparison with a frozen statement, the Lean kernel, Nanoda, and only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the final Lean statement and the definitions of the inverse limit, of word balls and of subexponential growth. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `AutTree` is defined as the group of compatible sequences in the finite wreath products, with the topology of the product of the finite levels. The statement gives a subgroup `H` that is finitely generated, dense in `AutTree`, and has a finite symmetric generating set with 1 for which `log |ball n| / n → 0`. Balls are the powers of this set.
