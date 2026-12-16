---
rg: 2
id: nilradical-kourovka-8-50-citation
kind: route
title: Import Nilradical's answer to Kourovka 8.50 (Lean proof recorded by them)
target: nilradical-kourovka-8-50
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Neumann.kourovka_8_50` in `Kourovka/Problem850/Neumann.lean`, github.com/alunik/kourovka-lean at commit `7aadd605c7b65bc4c4adf8860caf630a09271a82`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/Kourovka/Problem850/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports a clean build, the comparison of the statement, the Lean kernel checks, Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with its definitions. We also followed the proof sketch by hand, as far as the claim page gives it. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The theorem gives a finitely generated `G` with trivial second derived subgroup, a nontrivial additive group `V` with a module structure over `MonoidAlgebra ℤ G`, a vector whose span is everything, and a linear isomorphism from `V` to `V × V`. The remark about `Z ≀ Z` is not in the Lean statement.
