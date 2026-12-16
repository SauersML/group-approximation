---
rg: 2
id: nilradical-kourovka-21-11b-citation
kind: route
title: Import Nilradical's answer to Kourovka 21.11(b) (Lean proof recorded by them)
target: nilradical-kourovka-21-11b
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Bergman.kourovka_21_11b` in `Kourovka/Problem2111b/Bergman.lean`, github.com/alunik/kourovka-lean at commit `7aadd605c7b65bc4c4adf8860caf630a09271a82`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/Kourovka/Problem2111b/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports agreeing builds, a comparison with the reference statement, the Lean kernel checks, Nanoda, and only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with the definitions it uses. We did not build the project. One agent of ours has read the proof in Lean, see "Status" on the claim page.

**From the Lean statement to the claim.** `Filter.Product U G` is the set of families modulo equality on a set in `U`. The theorem excludes a map `φ` from it to the permutations of `X` that is multiplicative on representatives and whose range is exactly the set of permutations with finite support. Nonprincipal is stated as `U ≠ pure i` for all `i`.
