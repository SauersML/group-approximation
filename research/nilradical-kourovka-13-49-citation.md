---
rg: 2
id: nilradical-kourovka-13-49-citation
kind: route
title: Import Nilradical's answer to Kourovka 13.49 (Lean proof recorded by them)
target: nilradical-kourovka-13-49
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Kourovka1349.kourovka_13_49` in `Kourovka/Problem1349/Kourovka1349/Theorem.lean`, github.com/alunik/kourovka-lean at commit `340752ade95cb80178f70ec1ad95d8204a9adef1`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/Kourovka/Problem1349/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports a comparison with a separately fixed statement, replays with the Lean kernel, a check with the independent program Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the verification record and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The Lean statement assumes a Hausdorff group topology and that the set of ultrafilters that are free (below the cofinite filter) and converge to 1 is infinite. It gives a set `S` such that `S` and its complement are dense. The claim says the same. The remark on Problem 13.48 is ours and is not part of the import.
