---
rg: 2
id: nilradical-kourovka-16-89-citation
kind: route
title: Import Nilradical's answer to Kourovka 16.89 (Lean proof recorded by them)
target: nilradical-kourovka-16-89
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Bergman.kourovka_16_89`, `Bergman.bounded` in `Kourovka/Problem1689/Bergman.lean`, github.com/alunik/kourovka-lean at commit `7aadd605c7b65bc4c4adf8860caf630a09271a82`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/Kourovka/Problem1689/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports the checks named on the claim page and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the Notebook's text of the question, and the final Lean statement. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `kourovka_16_89` is point 1: for every set `S` whose generated subgroup is everything there is one `N`, and every automorphism is the product of a list of at most `N` entries, each in `S` or inverse to an element of `S`. `bounded` is point 2. The free group is `FreeGroup X` for an infinite type `X` in any universe. The consequence about isometric actions is ours and not in Lean.
