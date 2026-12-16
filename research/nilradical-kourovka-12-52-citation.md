---
rg: 2
id: nilradical-kourovka-12-52-citation
kind: route
title: Import Nilradical's answer to Kourovka 12.52 (Lean proof recorded by them)
target: nilradical-kourovka-12-52
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K1252.hopfian` in `Kourovka/Problem1252/K1252.lean`, github.com/alunik/kourovka-lean at commit `cddd1590dcb0baae8061bdd512e913a94aab054f`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/164b795ca63cd80551f366f3241d5007f036fe4d/Kourovka/Problem1252/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports a comparison with a separately fixed statement, replays with the Lean kernel, a check with the independent program Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the verification record and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The Lean statement is about any type `G` with a group and a lattice structure whose order is kept by multiplication on both sides, and a finite family `x` on which `G` is free in the sense of the universal property for all such groups. Its definition `Hopfian G` says that every group endomorphism that keeps joins and meets and is onto is one-to-one. This is point 1. Point 2 is the second theorem, `K1252.direct_finite`.
