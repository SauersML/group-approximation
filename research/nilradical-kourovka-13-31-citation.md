---
rg: 2
id: nilradical-kourovka-13-31-citation
kind: route
title: Import Nilradical's answer to Kourovka 13.31 (Lean proof recorded by them)
target: nilradical-kourovka-13-31
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K131.kourovka_13_31` in `Kourovka/Problem1331/K131/Theorem.lean`, github.com/alunik/kourovka-lean at commit `340752ade95cb80178f70ec1ad95d8204a9adef1`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/Kourovka/Problem1331/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports a comparison with a separately fixed statement, replays with the Lean kernel, a check with the independent program Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the verification record and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The Lean statement is the definition `Answer` of the project, which we read: for every `t` a finite set and a transitive primitive permutation group on it, a triple of points with trivial stabilizer, no such pair, and a greedy run that ends with the trivial group and has length at least `t`. Each step of a run takes a point of a largest orbit of the present stabilizer. A base of one point is excluded, since a base of one point would give one of two.
