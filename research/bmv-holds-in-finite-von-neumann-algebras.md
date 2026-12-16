---
rg: 2
id: bmv-holds-in-finite-von-neumann-algebras
kind: claim
title: "The Bessis-Moussa-Villani theorem and its corrected refinement hold in every finite von Neumann algebra with a faithful normal trace (Păunescu, Rădulescu and Thom; Dinh, Ho and Le)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Liviu Păunescu, Florin Rădulescu and Andreas Thom, [*The Bessis-Moussa-Villani conjecture in finite von Neumann algebras*](https://arxiv.org/abs/2611.23122), arXiv 2611.23122v1, 17 November 2026, Theorem A; Trung Hoa Dinh, Minh Toan Ho and Cong Trinh Le, [*The corrected BMV conjecture and centrality in finite von Neumann algebras*](https://arxiv.org/abs/2612.04952), arXiv 2612.04952v1, 3 December 2026, Theorem 8.

**Statement.** Let `M` be a finite von Neumann algebra with a faithful normal tracial state `τ`.
1. (First paper.) If `A, B ∈ M` are positive, then for all `0 ≤ k ≤ m` the sum of the traces of all words with `k` letters `B` and `m - k` letters `A` is nonnegative. If `H = H*` and `V ≥ 0` in `M`, then `t ↦ τ(e^(H - tV))` is on `[0, ∞)` the Laplace transform of a unique finite positive measure, supported between the least and the largest point of the spectrum of `V`.
2. (Second paper.) Let `A, B ∈ M` be positive and let `D` be the image of `B` under the trace-preserving conditional expectation onto the elements of `M` that commute with `A`. Then the average of the traces of all words with `n` letters `A` and `m` letters `B` is at least `τ(A^n D^m)`. Equality holds for `m ≤ 1`, and for `m ≥ 2` only if `A` and `B` commute.

**The question it answers.** For matrices part 1 is the conjecture of Bessis, Moussa and Villani of 1975, proved by Stahl, and part 2 is due to Dinh, Le and Vuong ([arXiv 2610.31851](https://arxiv.org/abs/2610.31851), version 1 of 22 October 2026). If `M` embeds, with its trace, in an ultraproduct of matrix algebras, part 1 follows from the case of matrices; the theorem needs no such embedding.

**What it gives us.** Both parts hold for the von Neumann algebra of every countable group with its canonical trace, whether or not it embeds in an ultraproduct of matrix algebras. No page here uses it yet.
