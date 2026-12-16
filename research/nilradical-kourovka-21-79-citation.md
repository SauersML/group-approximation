---
rg: 2
id: nilradical-kourovka-21-79-citation
kind: route
title: Import Nilradical's answer to Kourovka 21.79 (Lean proof recorded by them)
target: nilradical-kourovka-21-79
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K2179.answer` in `Kourovka/Problem2179/K2179/Theorem.lean`, github.com/alunik/kourovka-lean at commit `340752ade95cb80178f70ec1ad95d8204a9adef1`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/Kourovka/Problem2179/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports agreeing builds, a comparison with the reference statement, the Lean kernel checks, Nanoda, and only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `Question` asks for a nontrivial type with group structure and linear order, invariance under left multiplication, a number `d` and generators indexed by `Fin d`, and for every `g` the limit of `wordLength (g ^ n) / n` equal to 0. The word length is Mathlib's length in signed generators.
