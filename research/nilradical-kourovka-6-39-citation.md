---
rg: 2
id: nilradical-kourovka-6-39-citation
kind: route
title: Import Nilradical's answer to Kourovka 6.39 (Lean proof recorded by them)
target: nilradical-kourovka-6-39
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Cartesian.kourovka_6_39_cartesian` in `Kourovka/Problem639/Cartesian/Notebook.lean`, github.com/alunik/kourovka-lean at commit `7aadd605c7b65bc4c4adf8860caf630a09271a82`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/Kourovka/Problem639/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports a clean build, the comparison of the statement, the Lean kernel checks, Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with its definitions. We did not build the project. One agent of ours has read the proof in Lean, see "Status" on the claim page.

**From the Lean statement to the claim.** The Lean theorem gives a class `C` of groups (in any fixed universe) with `Radical C` (the three closure properties), `Products C` (products of families indexed by any type in the universe), membership of every abelian group, and a group that is not in `C`.
