---
rg: 2
id: nilradical-kourovka-14-17-citation
kind: route
title: Import Nilradical's answer to Kourovka 14.17 (Lean proof recorded by them)
target: nilradical-kourovka-14-17
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K1417.kourovka_14_17`, `K1417.presentation` in `Kourovka/Problem1417/K1417/Theorem.lean`, github.com/alunik/kourovka-lean at commit `a46e19a0c3c2b6f007b5635072a08af9f70796c5`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/Kourovka/Problem1417/verification.json) (14 December 2026, Lean 4.36.0-rc1) reports the checks named on the claim page and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the Notebook's text of the question, and the final Lean statement. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `Answer n` is the statement for rank `n + 3`, for every natural number `n`. `Presents` is points 1 and 2: a map of the letters to any monoid that respects all relations `w = 1` of length at most 30 respects all equalities that hold in `K`. `Essential` is point 3. The last sentence of point 3 is a consequence and is not in the Lean statement. That such a list `c` exists is part of the statement; that it can be computed is only in the written proof.
