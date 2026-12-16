---
rg: 2
id: nilradical-kourovka-11-89-citation
kind: route
title: Import Nilradical's answer to Kourovka 11.89 (Lean proof recorded by them)
target: nilradical-kourovka-11-89
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Rychkov.kourovka_11_89` in `Kourovka/Problem1189/Rychkov/Notebook.lean`, github.com/alunik/kourovka-lean at commit `7aadd605c7b65bc4c4adf8860caf630a09271a82`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/Kourovka/Problem1189/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports a comparison with a separately fixed statement, replays with the Lean kernel, a check with the independent program Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the verification record and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The Lean statement is an equivalence for an infinite index set `I` and an abelian group `A`: `A` is an image of `Z^I` if and only if `A` has at most as many elements as `I` has subsets and there is a map `m` as in the claim. We read the definitions.
