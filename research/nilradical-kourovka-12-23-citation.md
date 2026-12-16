---
rg: 2
id: nilradical-kourovka-12-23-citation
kind: route
title: Import Nilradical's answer to Kourovka 12.23 (Lean proof recorded by them)
target: nilradical-kourovka-12-23
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K1223.kourovka_12_23` in `Kourovka/Problem1223/K1223/Theorem.lean`, github.com/alunik/kourovka-lean at commit `a46e19a0c3c2b6f007b5635072a08af9f70796c5`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/Kourovka/Problem1223/verification.json) (14 December 2026, Lean 4.36.0-rc1) reports a comparison with a separately fixed statement, replays with the Lean kernel, a check with the independent program Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the verification record and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The Lean statement is a conjunction: the recurrence gives the index of permutability of `S_n` for every `n`, and the two lower bounds. We read the definitions. No closed formula is claimed.
