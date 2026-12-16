---
rg: 2
id: nilradical-kourovka-11-69-citation
kind: route
title: Import Nilradical's answer to Kourovka 11.69 (Lean proof recorded by them)
target: nilradical-kourovka-11-69
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K1169.classification` in `Kourovka/Problem1169/K1169.lean`, github.com/alunik/kourovka-lean at commit `cddd1590dcb0baae8061bdd512e913a94aab054f`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/164b795ca63cd80551f366f3241d5007f036fe4d/Kourovka/Problem1169/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports a comparison with a separately fixed statement, replays with the Lean kernel, a check with the independent program Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the verification record and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The Lean statement `K1169.classification` is a conjunction of the three parts of the claim: every datum that passes the test gives a group, every group comes from a datum, and two data give isomorphic actions exactly under the stated condition. The group `D` of the claim is found as the stabilizer of the marked pair, and any rotation in the group can serve as `r`. We read the definitions behind it.
