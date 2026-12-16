---
rg: 2
id: nilradical-kourovka-9-44-citation
kind: route
title: Import Nilradical's answer to Kourovka 9.44 (Lean proof recorded by them)
target: nilradical-kourovka-9-44
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K944.kourovka_9_44` in `Kourovka/Problem944/K944/Theorem.lean`, github.com/alunik/kourovka-lean at commit `a46e19a0c3c2b6f007b5635072a08af9f70796c5`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/Kourovka/Problem944/verification.json) (14 December 2026, Lean 4.36.0-rc1) reports a comparison with a separately fixed statement, replays with the Lean kernel, a check with the independent program Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the verification record and the final Lean statement with the definitions it uses. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The Lean statement is an equivalence for every Hausdorff topological group, with "compact" for all sets involved. Local compactness and local solubility, which the question assumes, are not needed. The claim repeats the equivalence.
