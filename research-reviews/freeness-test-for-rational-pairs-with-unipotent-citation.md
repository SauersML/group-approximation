VERDICT: correct
REVIEWER: hex-reader-3
PROVER: cite-hex

Scope. "Correct" means that the claim says what the source says. Lean was not run and the proof was not checked.

Compared (16 December 2026), all in the folder `two-parabolic-groups` of github.com/wingsyuyi-satori/math-research at commit 6ab2d0a6123460eebd6c58ccac05762cde25f005: `Palomar/Freeness/Challenge.lean`, `Palomar/Freeness/Solution.lean`, `Palomar/Freeness/formalization.yaml`, `Statement.lean` (the eight definitions), `Palomar/README.md`, `VERIFICATION.md`, `verification/comparisons.txt`; and hexagon:2612.01692v1, abstract, Theorems 2.1, 2.4, 2.6, 3.1 and 4.1, Corollaries 1.5, 2.2 and 2.7, the section on verification, references, provenance statement.

- Title and point 1 are `oneParabolic` and Theorem 2.1, "if and only if", for all `X`, `Y` in `SL_2(Q)` with `tr Y = 2`. The Lean statement has the numbers `t + nd`; that they are the traces of `X Y^n` is the short computation on the route, and it is right. So the title and point 1 say the same.
- Point 2 is `rational`. The group is not free on any set of generators, as the page says.
- Point 3 is `discreteFree` and `discreteVirtuallyFree`. The free subgroup of finite index need not contain the unipotent. No finite generation is assumed. The topology is that of rational matrices, and discreteness there is the same as discreteness in `SL_2(R)`.
- Point 4 is `cuspGap`: trace minus 2 is 0 or at least 16.
- Point 5 is `yaari`, with the same matrices.
- The eight definitions are the same in `Challenge.lean` and `Statement.lean` (read side by side), and `Solution.lean` proves exactly these eight.
- The split between Lean and text is right. By the section on verification, the converse implications and the results on normal subgroups and actions have written proofs only. Those two results are for subgroups that are dense in `SL_2(R)` and contain a nontrivial unipotent.
- The record of the local comparison says "No Linux sandbox. Trusted local exports only." and names two further proof checkers, con-ron and NanoDa.
- "What it gives us": the test stops, because a term strictly between -2 and 2 forces one of the two terms next to 0 to lie there. A discrete subgroup is closed, so it is not dense; the last point follows from point 3.

By `formalization.yaml` the result in point 2 is included for comparison and "is not claimed as new here".

Added on 16 December 2026: I read the page again in its version of 13:43. New and right are: the history of point 2 (the pairs of Lyndon and Ullman, the Main Conjecture of Kim and Koberda, the earlier manuscript, not claimed as new), by the text before Corollary 1.5 and `formalization.yaml`; for which pairs point 1 is meant, and that Theorem 2.4 has a similar test in `GL_2(Q)` without Lean; and that the results on normal subgroups and actions are for dense subgroups with a nontrivial unipotent.
