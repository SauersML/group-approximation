---
rg: 2
id: nilradical-kourovka-10-55-citation
kind: route
title: Import Nilradical's answer to Kourovka 10.55 (Lean proof recorded by them)
target: nilradical-kourovka-10-55
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Mader.kourovka_10_55` in `Kourovka/Problem1055/Mader/Notebook.lean`, github.com/alunik/kourovka-lean at commit `7aadd605c7b65bc4c4adf8860caf630a09271a82`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/Kourovka/Problem1055/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports a comparison with a separately fixed statement, replays with the Lean kernel, a check with the independent program Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the verification record and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The Lean statement is an equivalence for an abelian `p`-group: slender over its endomorphism ring if and only if the conditions of the claim hold. We read the definitions of slender, of a complete chain and of the matrices.
