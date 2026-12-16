---
rg: 2
id: nilradical-kourovka-12-34-citation
kind: route
title: Import Nilradical's answer to Kourovka 12.34 (Lean proof recorded by them)
target: nilradical-kourovka-12-34
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Kazarin.kourovka_12_34` in `Kourovka/Problem1234/K1234/Theorem.lean`, github.com/alunik/kourovka-lean at commit `a46e19a0c3c2b6f007b5635072a08af9f70796c5`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/Kourovka/Problem1234/verification.json) (14 December 2026, Lean 4.36.0-rc1) reports a comparison with a separately fixed statement, replays with the Lean kernel, a check with the independent program Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the verification record and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The Lean statement gives, for each finite group `Q`, one list of rational weights that satisfies the interpolation equations, and then the equivalence of the claim for all finite `G`, all homomorphisms onto `Q` with commutative kernel and all choices of representatives. The interpolation equations depend only on the order of `Q` and have only one solution, so the weights do too. We read the definitions, among them that each irreducible character is counted once.
