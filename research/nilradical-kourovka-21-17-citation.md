---
rg: 2
id: nilradical-kourovka-21-17-citation
kind: route
title: Import Nilradical's answer to Kourovka 21.17 (Lean proof recorded by them)
target: nilradical-kourovka-21-17
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Bergman.kourovka_21_17` in `Kourovka/Problem2117/Bergman/Notebook.lean`, github.com/alunik/kourovka-lean at commit `7aadd605c7b65bc4c4adf8860caf630a09271a82`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/Kourovka/Problem2117/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports agreeing builds, a comparison with the reference statement, the Lean kernel checks, Nanoda, and only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** Metabelian is stated as: the commutator subgroup of `G` is commutative. Point 1 is a surjective homomorphism from a subgroup of `ι → G`, `ι` finite, onto `T`. Point 2 excludes an injective homomorphism from `T` to `Q` for every index type `I`, every family of subgroups, and every surjection from the product to `Q`, with `I` and `Q` in the same arbitrary universe.
