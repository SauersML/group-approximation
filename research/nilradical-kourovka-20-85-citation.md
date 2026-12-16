---
rg: 2
id: nilradical-kourovka-20-85-citation
kind: route
title: Import Nilradical's answer to Kourovka 20.85 (Lean proof recorded by them)
target: nilradical-kourovka-20-85
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K2085.classification` in `Kourovka/Problem2085/K2085.lean`, github.com/alunik/kourovka-lean at commit `340752ade95cb80178f70ec1ad95d8204a9adef1`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/Kourovka/Problem2085/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports agreeing builds, a comparison with the reference statement, the Lean kernel checks, Nanoda, and only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `Tame g` says that `g` is not primitive and that for every subgroup `H` and `n > 0` with `g^n ∈ H` and no smaller positive power in `H`, `g^n` is primitive in `H` or `H.index = n`. In Lean an infinite index counts as 0, so the second case means finite index `n`. `Primitive` means being sent to a letter by some isomorphism with a free group. `PureSurface g` gives an automorphism that sends `g` to a product of blocks, all of the form `xx` or all of the form `xyx⁻¹y⁻¹`, in which every basis letter is used by exactly one block. The basis is finite and has at least two letters.
