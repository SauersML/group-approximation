---
rg: 2
id: nilradical-kourovka-9-39-citation
kind: route
title: Import Nilradical's answer to Kourovka 9.39 (Lean proof recorded by them)
target: nilradical-kourovka-9-39
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Neumann.kourovka_9_39` in `Kourovka/Problem939/Neumann.lean`, github.com/alunik/kourovka-lean at commit `7aadd605c7b65bc4c4adf8860caf630a09271a82`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/Kourovka/Problem939/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports a comparison with a separately fixed statement, replays with the Lean kernel, a check with the independent program Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the verification record and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The Lean statement is about a countably infinite type and a cardinal `m` with `ℵ₀ ≤ m ≤ 2^ℵ₀`. It gives a subgroup of the permutations whose set of orbits on the power set has cardinality `m`. No axiom beyond the three standard ones of Lean is used, so nothing like Martin's axiom enters.
