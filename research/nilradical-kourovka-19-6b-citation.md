---
rg: 2
id: nilradical-kourovka-19-6b-citation
kind: route
title: Import Nilradical's answer to Kourovka 19.6(b) (Lean proof recorded by them)
target: nilradical-kourovka-19-6b
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K196.kourovka_19_6b` in `Kourovka/Problem196b/K196/Theorem.lean`, github.com/alunik/kourovka-lean at commit `340752ade95cb80178f70ec1ad95d8204a9adef1`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/Kourovka/Problem196b/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports a clean build, a strict comparison of the statement, both kernel replays, Nanoda, and only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** Lean takes two subgroups `A true`, `A false` of a group that generate it, each with an element outside the other, such that no nonempty alternating product of elements outside the intersection is trivial. By the normal form theorem this says that the group is the amalgam of the two over `H = A true ⊓ A false`, with `H` proper in both. The law is a nontrivial element of a free group of countable rank that vanishes under every map to `H`. `lower G` is defined with subgroups `S`, and the same file proves (`mem_lower_iff_subsets`) that arbitrary subsets give the same thing. The conclusion is `lower G ≤ edge A`.
