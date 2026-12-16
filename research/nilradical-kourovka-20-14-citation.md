---
rg: 2
id: nilradical-kourovka-20-14-citation
kind: route
title: Import Nilradical's answer to Kourovka 20.14(a), (b) (Lean proof recorded by them)
target: nilradical-kourovka-20-14
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K2014.bergman` in `Kourovka/Problem2014/K2014.lean`, github.com/alunik/kourovka-lean at commit `7aadd605c7b65bc4c4adf8860caf630a09271a82`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/Kourovka/Problem2014/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports agreeing builds, a comparison with the reference statement, the Lean kernel checks, Nanoda, and only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `InVar G H` says that every word that vanishes on `G` vanishes on `H`. `Fits G I` gives a subgroup `S ≤ G` and homomorphisms `ι_i : G → S`, `i ∈ I`, such that for every `H` with `InVar G H` and all homomorphisms `f_i : G → H` there is exactly one `φ : S → H` with `φ ∘ ι_i = f_i`. As a subgroup of `G`, `S` lies in the variety, so it is the coproduct of `I` copies. An embedded coproduct can be replaced by its image. The theorem says `Fits G Bool` and not `Fits G (Fin 3)`.
