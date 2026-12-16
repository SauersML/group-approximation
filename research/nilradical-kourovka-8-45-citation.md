---
rg: 2
id: nilradical-kourovka-8-45-citation
kind: route
title: Import Nilradical's answer to Kourovka 8.45 (Lean proof recorded by them)
target: nilradical-kourovka-8-45
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Merzlyakov.kourovka_8_45` in `Kourovka/Problem845/Merzlyakov/Word.lean`, github.com/alunik/kourovka-lean at commit `340752ade95cb80178f70ec1ad95d8204a9adef1`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/Kourovka/Problem845/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports a clean build, the comparison of the statement, the Lean kernel checks, Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with its definitions. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** Two theorems. `kourovka_8_45` is point 2, for surjective homomorphisms or for all homomorphisms, one convention throughout. `hereditary_iff` is point 1, with surjections; it lists closure under products and quotients, and the word *variety* in our title is Birkhoff's theorem.
