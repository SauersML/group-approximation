---
rg: 2
id: nilradical-kourovka-19-26-citation
kind: route
title: Import Nilradical's answer to Kourovka 19.26 (Lean proof recorded by them)
target: nilradical-kourovka-19-26
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Hamidoune.kourovka_19_26` in `Kourovka/Problem1926/Hamidoune.lean`, github.com/alunik/kourovka-lean at commit `7aadd605c7b65bc4c4adf8860caf630a09271a82`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/Kourovka/Problem1926/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports agreeing builds, a comparison with the reference statement, the Lean kernel checks, Nanoda, and only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** Lean states: for every integer `m ≥ 2` that bounds the size of every subgroup `H` with `gH ⊆ D` for some `g`, `2(|A|+|B|) ≤ |AB| + |D| + 2m`. Such an `H` is finite because `D` is finite, and `|H| = |gH|`. The least such `m` is the maximum in the claim, also when `D` is empty. Division by 2 gives the inequality.
