---
rg: 2
id: nilradical-kourovka-13-24-citation
kind: route
title: Import Nilradical's answer to Kourovka 13.24 (Lean proof recorded by them)
target: nilradical-kourovka-13-24
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K1324.kourovka_13_24` in `Kourovka/Problem1324/Kourovka1324/Theorem.lean`, github.com/alunik/kourovka-lean at commit `7aadd605c7b65bc4c4adf8860caf630a09271a82`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/Kourovka/Problem1324/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports a comparison with a separately fixed statement, replays with the Lean kernel, a check with the independent program Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the verification record and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The Lean statement assumes a Hausdorff group topology that is not discrete, and that the set of ultrafilters below the neighbourhood filter of 1 is finite. The principal ultrafilter is counted, which changes nothing. It gives an open, countable, infinite subgroup with `x * x = 1`. The claim says the same. The remark on Problem 13.25 is ours and is not part of the import.
