---
rg: 2
id: nilradical-kourovka-14-5c-citation
kind: route
title: Import Nilradical's answer to Kourovka 14.5(c) (Lean proof recorded by them)
target: nilradical-kourovka-14-5c
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Arnautov.kourovka_14_5c` in `Kourovka/Problem145c/Arnautov/Notebook.lean`, github.com/alunik/kourovka-lean at commit `7aadd605c7b65bc4c4adf8860caf630a09271a82`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/Kourovka/Problem145c/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports the checks named on the claim page and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the Notebook's text of the question, and the final Lean statement. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** Mathlib orders topologies the other way round: smaller means finer. So the Lean statement has `c < b < a` for `τ_2`, `τ_1`, `τ_0`, and the infinite sequence is strictly decreasing there. The two gaps are excluded for all group topologies, not only for Hausdorff ones. Countable and infinite are both in the statement; the description of `G` is not.
