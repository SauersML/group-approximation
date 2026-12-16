---
rg: 2
id: nilradical-kourovka-18-3-citation
kind: route
title: Import Nilradical's answer to Kourovka 18.3 (Lean proof recorded by them)
target: nilradical-kourovka-18-3
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Amberg.kourovka_18_3` in `Kourovka/Problem183/Amberg/Notebook.lean`, github.com/alunik/kourovka-lean at commit `7aadd605c7b65bc4c4adf8860caf630a09271a82`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/Kourovka/Problem183/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports the checks named on the claim page and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the Notebook's text of the question, and the final Lean statement. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `G = AB` is stated for single products, centres are taken inside `A` and `B`, and the last part says for every `H` of finite index that the commutator subgroup of `H` is not commutative. That `B` is abelian and the number 25 are not in the statement.
