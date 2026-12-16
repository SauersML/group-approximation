---
rg: 2
id: nilradical-kourovka-18-73a-citation
kind: route
title: Import Nilradical's answer to Kourovka 18.73(a) (Lean proof recorded by them)
target: nilradical-kourovka-18-73a
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Embedding1873.kourovka_18_73a` in `Kourovka/Problem1873a/Embedding.lean`, github.com/alunik/kourovka-lean at commit `7aadd605c7b65bc4c4adf8860caf630a09271a82`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/Kourovka/Problem1873a/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports the checks named on the claim page and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the Notebook's text of the question, and the final Lean statement. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** Derived length exactly `l` is stated as: the `l`-th term of the derived series is trivial and the one before is not. The same is stated for `H` with `l + 1`. The two generators, the injective map and the inclusion of its image in the commutator subgroup are all in the statement.
