---
rg: 2
id: nilradical-kourovka-17-1-citation
kind: route
title: Import Nilradical's answer to Kourovka 17.1 (Lean proof recorded by them)
target: nilradical-kourovka-17-1
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Isaacs.notebook_17_1` in `Kourovka/Problem171/Isaacs/Notebook.lean`, github.com/alunik/kourovka-lean at commit `7aadd605c7b65bc4c4adf8860caf630a09271a82`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/Kourovka/Problem171/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports the checks named on the claim page and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the Notebook's text of the question, and the final Lean statement. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The Lean statement gives a finite group and a set `P` of subgroups with: no member is `⊥` or `⊤`; for every `x ≠ 1` there is a unique member containing `x`; all members have the same cardinality; some member contains two elements that do not commute.
