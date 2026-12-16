---
rg: 2
id: nilradical-kourovka-17-98a-citation
kind: route
title: Import Nilradical's answer to Kourovka 17.98(a) (Lean proof recorded by them)
target: nilradical-kourovka-17-98a
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K1798.kourovka_17_98a` in `Kourovka/Problem1798a/K1798/Theorem.lean`, github.com/alunik/kourovka-lean at commit `340752ade95cb80178f70ec1ad95d8204a9adef1`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/Kourovka/Problem1798a/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports the checks named on the claim page and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the Notebook's text of the question, and the final Lean statement. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `SmallVar G` says that some sequence of finitely generated groups satisfying the identities of `G` contains every finitely generated group with these identities up to isomorphism (in the same universe as `G`, which is no restriction since finitely generated groups are countable). `InVar G H` says that every word in finitely many letters which is trivial under all assignments in `G` is trivial under all assignments in `H`. `MaxN G` is the chain condition for sequences. These are the notions in the claim.
