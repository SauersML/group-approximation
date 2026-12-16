---
rg: 2
id: nilradical-kourovka-5-16-citation
kind: route
title: Import Nilradical's answer to Kourovka 5.16 (Lean proof recorded by them)
target: nilradical-kourovka-5-16
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K516.kourovka_5_16` in `Kourovka/Problem516/K516/Theorem.lean`, github.com/alunik/kourovka-lean at commit `a46e19a0c3c2b6f007b5635072a08af9f70796c5`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/Kourovka/Problem516/verification.json) (14 December 2026, Lean 4.36.0-rc1) reports a clean build, the comparison of the statement, the Lean kernel checks, Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with its definitions. We also followed the proof sketch by hand, as far as the claim page gives it. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `LocallyLinear G` says that every finitely generated subgroup has an injective homomorphism to `GL_n(C)` for some `n`, and `EmbedsInFP G` that there is a finitely presented group with an injective homomorphism from `G`. The theorem gives a countable `G` with the first and without the second. Groups in the lowest universe suffice for both. The undecidable set is constructed in the same project (`linearFreenessProblem`), it is not a hypothesis.
