---
rg: 2
id: nilradical-kourovka-18-85-citation
kind: route
title: Import Nilradical's answer to Kourovka 18.85 (Lean proof recorded by them)
target: nilradical-kourovka-18-85
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Roman.kourovka_18_85`, `Roman.virtually_abelian_of_intersections` in `Kourovka/Problem1885/Roman.lean`, github.com/alunik/kourovka-lean at commit `7aadd605c7b65bc4c4adf8860caf630a09271a82`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/Kourovka/Problem1885/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports the checks named on the claim page and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the Notebook's text of the question, and the final Lean statement. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `RatSet` is defined by the three operations, starting from finite sets, with `Submonoid.closure` for `X*`. `IC G` is the hypothesis of point 1, `BooleanRat G` adds complements. `VA G` says that there is a subgroup of finite index in which multiplication is commutative. Point 1 is `Roman.virtually_abelian_of_intersections`, point 2 is `Roman.kourovka_18_85`.
