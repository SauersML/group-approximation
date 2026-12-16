---
rg: 2
id: nilradical-kourovka-3-48-citation
kind: route
title: Import Nilradical's answer to Kourovka 3.48 (Lean proof recorded by them)
target: nilradical-kourovka-3-48
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `K348.classification` in `Kourovka/Problem348/K348/Theorem.lean`, github.com/alunik/kourovka-lean at commit `a46e19a0c3c2b6f007b5635072a08af9f70796c5`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/Kourovka/Problem348/verification.json) (14 December 2026, Lean 4.36.0-rc1) reports a clean build, the comparison of the statement, the Lean kernel checks, Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch and the final Lean statement with its definitions. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `K348.classification` is the equivalence for every hereditary radical in a fixed universe, `K348.classification_p` the version for locally finite `p`-groups. The family of pairs is a set in the next universe, so it may be as large as a proper class. The words above follow the Lean definitions `Mark`, `Full`, `Safe`, `Labels`, `Cover`.
