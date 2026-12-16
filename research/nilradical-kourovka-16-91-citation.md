---
rg: 2
id: nilradical-kourovka-16-91-citation
kind: route
title: Import Nilradical's answer to Kourovka 16.91 (Lean proof recorded by them)
target: nilradical-kourovka-16-91
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `IAG.kourovka_16_91`, `IAG.factorization` in `Kourovka/Problem1691/IAG/Notebook.lean`, github.com/alunik/kourovka-lean at commit `7aadd605c7b65bc4c4adf8860caf630a09271a82`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/Kourovka/Problem1691/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports the checks named on the claim page and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the Notebook's text of the question, and the final Lean statement. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `factorization` is point 2, `kourovka_16_91` is point 1. Trivial on the abelianization is written as: `w` and its image have the same class in the abelianization of `FreeGroup X`, for all words `w`. The normal closure is the ordinary one in the group of all automorphisms, without any topology.
