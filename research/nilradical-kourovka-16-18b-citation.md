---
rg: 2
id: nilradical-kourovka-16-18b-citation
kind: route
title: Import Nilradical's answer to Kourovka 16.18(b) (Lean proof recorded by them)
target: nilradical-kourovka-16-18b
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K1618.kourovka_16_18b` in `Kourovka/Problem1618b/K1618/Theorem.lean`, github.com/alunik/kourovka-lean at commit `340752ade95cb80178f70ec1ad95d8204a9adef1`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/Kourovka/Problem1618b/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports the checks named on the claim page and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the Notebook's text of the question, and the final Lean statement. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The Lean statement is the claim: generators `a, b` with closure `⊤`, `derivedSeries K n = ⊥`, `derivedSeries K (n-1) ≠ ⊥`, and `∃! N` with the properties in point 2, where the order is chosen inside the condition on `N`.
