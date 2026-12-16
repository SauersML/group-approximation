---
rg: 2
id: kourovka-21-29-rizzoli-thomas-citation
kind: route
title: Import the answer of Rizzoli and Thomas to Kourovka 21.29 (Lean proof of one example recorded in the repository of the Nilradical project)
target: kourovka-21-29-rizzoli-thomas
requires: []
---
Citation import, at statement level. This route is as reliable as the source: a formal proof that we have not run.

**Source.** `Kourovka.P21_29.not_notebookStatement` in `Kourovka/Problems/P21_29/Solution.lean`, github.com/alunik/kourovka-lean at commit `65eafd745000fab01a7d73759f66fc9b88544efb`. Their [verification record](https://github.com/alunik/kourovka-lean/blob/65eafd745000fab01a7d73759f66fc9b88544efb/docs/verification.md) (9 September 2026, Lean 4.34.0-rc2) reports a full build and an axiom audit with only `propext`, `Classical.choice`, `Quot.sound`. It names no comparison with a frozen statement and no second proof checker.

**What we did.** On 16 December 2026 we read the problem page in the repository, the general verification record and the final Lean statement with its definitions. We did not build the project and did not read the proof in Lean.

**From the Lean statement to the claim.** `TrivialPairStabilizer G a b` says that the intersection of the stabilizers of `a` and `b` is the trivial subgroup. `NotebookStatement` says: for every finite `G` acting primitively, if some pair has this property, then for all `a`, `b` there is a `c` such that `a`, `c` and `b`, `c` have it. The theorem is its negation. Primitive is Mathlib's `IsPreprimitive`; it would allow a trivial action on one point, but there the statement is true, so no trivial example hides in it.
