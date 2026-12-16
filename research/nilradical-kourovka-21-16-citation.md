---
rg: 2
id: nilradical-kourovka-21-16-citation
kind: route
title: Import Nilradical's answer to Kourovka 21.16 (Lean proof recorded by them)
target: nilradical-kourovka-21-16
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Width.kourovka_21_16` in `Kourovka/Problem2116/Width.lean`, github.com/alunik/kourovka-lean at commit `7aadd605c7b65bc4c4adf8860caf630a09271a82`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/Kourovka/Problem2116/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports agreeing builds, a comparison with the reference statement, the Lean kernel checks, Nanoda, and only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** Both points are written with lists: `S` generates if every `g` is the product of a list with entries `a ∈ S` or `a⁻¹ ∈ S` (point 1) or with entries in `S` (point 2). The bound `n` may depend on `S`, as the Notebook says.
