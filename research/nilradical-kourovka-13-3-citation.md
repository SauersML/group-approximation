---
rg: 2
id: nilradical-kourovka-13-3-citation
kind: route
title: Import Nilradical's answer to Kourovka 13.3 (Lean proof recorded by them)
target: nilradical-kourovka-13-3
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Artamonov.notebook_13_3` in `Kourovka/Problem133/Artamonov/Notebook.lean`, github.com/alunik/kourovka-lean at commit `7aadd605c7b65bc4c4adf8860caf630a09271a82`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/Kourovka/Problem133/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports a comparison with a separately fixed statement, replays with the Lean kernel, a check with the independent program Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the verification record and the final Lean statement with the definitions it uses. We also followed the proof sketch by hand, as far as the claim page gives it. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The Lean statement gives a group `P` with the laws `M` (metabelian, `x^6 = 1`), uncountable and not countably generated, with the lifting property for surjections in `M`, and not a coproduct in `M` of countably generated groups. The words "infinitely generated" of the question follow from "not countably generated".
