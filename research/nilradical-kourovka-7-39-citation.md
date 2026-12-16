---
rg: 2
id: nilradical-kourovka-7-39-citation
kind: route
title: Import Nilradical's answer to Kourovka 7.39 (Lean proof recorded by them)
target: nilradical-kourovka-7-39
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K739.exact_result` in `Kourovka/Problem739/K739/Exact.lean`, github.com/alunik/kourovka-lean at commit `a46e19a0c3c2b6f007b5635072a08af9f70796c5`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/Kourovka/Problem739/verification.json) (14 December 2026, Lean 4.36.0-rc1) reports a clean build, the comparison of the statement, the Lean kernel checks, Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with its definitions. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** For each prime `p` and `s ≠ 0` the theorem gives an integer `d`, equal to the determinant `delta p s t`, with: the abelianization of the kernel of `quotientMap s` is finite if and only if `d ≠ 0`. The second half is point 1. `delta` is the determinant of `M^T M` for the matrix of the relations written out in the file `Arithmetic.lean`. That the image is `PSL_2(p)` is not in the Lean statement.
