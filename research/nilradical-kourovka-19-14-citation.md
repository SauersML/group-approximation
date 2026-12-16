---
rg: 2
id: nilradical-kourovka-19-14-citation
kind: route
title: Import Nilradical's answer to Kourovka 19.14 (Lean proof recorded by them)
target: nilradical-kourovka-19-14
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Budkin.kourovka_19_14` in `Kourovka/Problem1914/Budkin.lean`, github.com/alunik/kourovka-lean at commit `7aadd605c7b65bc4c4adf8860caf630a09271a82`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/Kourovka/Problem1914/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports agreeing builds, a comparison with the reference statement, the Lean kernel checks, Nanoda, and only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `q S` is the class of groups that satisfy all quasi-identities valid in `S`, `subs S` is the set of classes `T` with `q T = T` and `T ⊆ q S`, and `syls A` is the family of the Sylow subgroups of `A` for all primes. Lean says that some finite `A` has `(subs (syls A)).Finite` and `(subs {A}).Infinite`. Groups in the smallest universe are enough, because a failing rule already fails in a finitely generated subgroup.
