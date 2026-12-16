---
rg: 2
id: nilradical-kourovka-13-44-citation
kind: route
title: Import Nilradical's answer to Kourovka 13.44 (Lean proof recorded by them)
target: nilradical-kourovka-13-44
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Protasov.kourovka_13_44` in `Kourovka/Problem1344/Protasov/Notebook.lean`, github.com/alunik/kourovka-lean at commit `7aadd605c7b65bc4c4adf8860caf630a09271a82`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/Kourovka/Problem1344/verification.json) (12 December 2026, Lean 4.36.0-rc1) reports a comparison with a separately fixed statement, replays with the Lean kernel, a check with the independent program Nanoda, and the axioms `propext`, `Classical.choice`, `Quot.sound`.

**What we did.** On 16 December 2026 we read the record page, the proof sketch, the verification record and the final Lean statement with the definitions it uses. We also followed the proof sketch by hand, as far as the claim page gives it. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** The Lean statement gives a surjective map `c` from the free group on the natural numbers to a set with four elements, that is, a partition into four non-empty cells. For every cell and every finite set `F` with at most four elements it says that the product of the inverse of the cell, the cell and `F` is not everything. The order of the three factors is the one in the question. The upper bound five and the bound for `n` cells are not part of it.
