---
rg: 2
id: nilradical-kourovka-20-19-citation
kind: route
title: Import Nilradical's answer to Kourovka 20.19 (Lean proof recorded by them)
target: nilradical-kourovka-20-19
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Caprace.kourovka_20_19` in `Kourovka/Problem2019/Caprace.lean`, github.com/alunik/kourovka-lean at commit `7aadd605c7b65bc4c4adf8860caf630a09271a82`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/Kourovka/Problem2019/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports a clean build of all 63 modules, a fresh replay in the Lean kernel, and only the axioms `propext`, `Classical.choice`, `Quot.sound`. It says expressly that no Comparator or Nanoda check is recorded.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `Commensurated H` says for every `g` that the conjugate of `H` by `g` has finite relative index in `H`, that is, `[H : H ∩ gHg^{-1}] < ∞`. The theorem gives two subgroups of `FreeGroup Bool` that are infinite, commensurated and have intersection `⊥`. `LetterBias K` counts the two letters in the reduced word of each nontrivial element of `K`, with both signs.
