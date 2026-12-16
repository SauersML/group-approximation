---
rg: 2
id: nilradical-kourovka-20-47-citation
kind: route
title: Import Nilradical's answer to Kourovka 20.47 (Lean proof recorded by them)
target: nilradical-kourovka-20-47
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K2047.kourovka_20_47` in `Kourovka/Problem2047/K2047/Theorem.lean`, github.com/alunik/kourovka-lean at commit `340752ade95cb80178f70ec1ad95d8204a9adef1`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/Kourovka/Problem2047/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports agreeing builds, a comparison with the reference statement, the Lean kernel checks, Nanoda, and only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The theorem gives a finite index type with 7 elements, a compact Hausdorff space homeomorphic to `ℕ → Bool`, and an injective homomorphism `ρ` from the free group to its homeomorphisms. Dense orbits are stated for every point. Strong proximality is stated as: every point mass lies in the weak closure of every orbit of probability measures. The last clause is the negation of the density of `{y | ρ g y = y → g = 1}`.
