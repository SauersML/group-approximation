---
rg: 2
id: torsion-free-trace-conjecture-fails-for-1x1-matrices
kind: claim
title: "The trace conjecture for torsion-free groups fails already for 1x1 matrices: some projection in a reduced group C*-algebra has a trace strictly between 0 and 1"
---

**ESTABLISHED (2026-12-16)** by `trace-conjecture-fails-from-kadison-kaplansky`.

Let `G` be a torsion-free group with canonical trace `τ` on `C*_r(G)`. The *trace conjecture* said that `τ(p)`, the sum of the traces of the diagonal entries, is an integer for every projection `p` in a matrix algebra over
`C*_r(G)`. It would follow from the Baum-Connes conjecture for `G`.

**It is false, and no matrices are needed.** There is a finitely generated torsion-free group `G` and a projection `p` in `C*_r(G)` itself with `0 < τ(p) < 1`.

**Whose result this is.** This is only another way to read the counterexample of OpenAI to the conjecture of Kadison and Kaplansky, [*A torsion-free counterexample to the Kadison–Kaplansky projection
conjecture*](https://github.com/openai/math/tree/main/preprints/A-Torsion-Free-Counterexample-to-the-Kadison-Kaplansky-Projection-Conjecture-September-23-2026), 23 September 2026, Theorem 1.1. There the trace is even below 1/2.

**What it does not say.** The strong Atiyah conjecture for torsion-free groups is about matrices over the group ring, and it is not touched. The version with matrices, and which values can occur, is on
`torsion-free-matrix-trace-defect-exists`.
