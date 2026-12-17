---
rg: 2
id: mixing-actions-of-rn-are-mixing-of-all-orders
kind: claim
title: "Every mixing action of R^n is mixing of all orders, and so is every one of a second countable locally compact abelian group without compact open subgroups"
distinct_from:
  mixing-implies-mixing-of-all-orders: "that is OpenAI's theorem for one transformation and for flows with one real time. Here time has several dimensions, where the statement is false for the lattice Z^2."
  mixing-not-of-order-three-for-square-of-prufer-group: "that is an example where the statement is false, for a discrete group."
---

This rests on OpenAI's proof (2026) for one transformation. **The structural part, Sections 3 to 5 of their paper, is theirs and is used here for other groups of times.** What is added is a short last step, which for these groups replaces the use of entropy.

**Theorem.** Let `G` be a second countable locally compact abelian group without compact open subgroups; for example `R^n` with `n ≥ 1`, or `R × Z^m`. Let `G` act on a probability space, preserving the measure, so that `g ↦ μ(A ∩ gA)` is continuous for each measurable `A`. Suppose that the action is mixing: `μ(A ∩ gB) → μ(A)μ(B)` for all measurable `A, B` when `g` leaves every compact subset of `G`. Then it is mixing of all orders: for all `k` and all measurable `A_1, ..., A_k`

`μ(d_1A_1 ∩ ... ∩ d_kA_k) → μ(A_1) ... μ(A_k)`

when all differences `d_i - d_j`, `i ≠ j`, leave every compact subset of `G`.

By the structure theorem for locally compact abelian groups the condition on `G` means that `G` contains a closed subgroup isomorphic to `R`.

**The question it answers.** Rokhlin asked in 1949 whether mixing implies mixing of all orders. For actions of `Z²` the answer is no (F. Ledrappier 1978). For `R^n` the question is V. Ryzhikov's. In 1997 he wrote: "the question for `R²`-flows remains open. The author believes that Ledrappier's actions are not included in a flow" (*Intertwinings of tensor products, and the stochastic centralizer of dynamical systems*, Sb. Math. 188:2, 237-263, Section 3). In his survey *Multiple mixing, 75 years of Rokhlin's problem* (arXiv:2411.07234, November 2024, Section 3) he conjectures that the answer for `R^n` is yes, and writes that he did so more than 30 years earlier. For `n = 1` the answer is Corollary 8.1 of OpenAI's paper. We found no answer for `n ≥ 2`.

**A consequence.** A mixing action of `Z^n` that extends to any continuous action of `R^n` is mixing of all orders. For such an extension is itself mixing: let `g_j → ∞` in `R^n`, write `g_j = n_j + r_j` with `n_j ∈ Z^n` and `r_j` in the unit cube, and pass to a subsequence with `r_j → r`. Then `μ(A ∩ g_jB)` and `μ(A ∩ n_j(rB))` differ by at most `μ(r_jB Δ rB) → 0`, and the second one tends to `μ(A)μ(B)`. In the same way a mixing action of `Z^n` that extends to a *mixing* action of `R × Z^n` is mixing of all orders.

**What was known before.** *The extreme failures were excluded by S. Tikhonov.* In Ledrappier's example there are sets `A_j` and times `g_j(i)` for which every proper subfamily becomes independent, while the measure of the symmetric difference of all `g_j(i)A_j` tends to 0 or 1. Tikhonov proved that no continuous action of `R^d` has such sets and times, for any number of sets (*Multiple mixing with respect to noncoinciding sets*, Proc. Steklov Inst. Math. 308, 2020, 229-237, Corollary 2.3). For three equal sets this is in a paper of 2015, **in which it is concluded that Ledrappier's action of `Z²` can't be embedded in an action of the plane** (*On the absence of multiple mixing and on the centralizer of measure-preserving actions*, Math. Notes 97, 652-656; we know it from its review in zbMATH). The proof of 2020 is short and shows the germ of the last step here: in the extreme case the continuous function `g ↦ μ(gA_1 ∩ A_1)` can take only three values, so it would be constant. The theorem above excludes every failure of mixing of any order, not only the extreme ones; what takes the place of the three values are the blocks of OpenAI's proof.

*Under an additional condition the theorem was proved by V. Ryzhikov.* In 1996 for `R^n` when the stochastic centralizer is simple (*Stochastic intertwinings and multiple mixing of dynamical systems*, J. Dyn. Control Syst. 2, 1-19; known to us from an excerpt), and in 1997, in the paper named above, for the larger class of "ω-simple" actions of `R^n` (Section 5). That small times allow small perturbations of a joining, and that this should separate continuous time from discrete time, is an idea of these papers and of his survey.

**Continuity is needed.** If one lets `R²` act on the product of copies of Ledrappier's system over `R²/Z²` by co-induction, the action is mixing and not mixing of order 3. But `g ↦ μ(A ∩ gA)` is not continuous for it.

**The reason.** If mixing of some order fails, OpenAI's proof finds a countable family of finite blocks of functions of modulus 1. Time permutes the blocks, and one block keeps a fixed correlation with the system. In a discrete group time can move the blocks around, and this is what happens in Ledrappier's example. But different blocks are orthogonal, so a small time can't carry one block to another. So if time is connected, all blocks stand still. A block that stands still has no correlation with a mixing system in the limit.

**What it uses.** OpenAI, [*Rokhlin's multiple-mixing problem for one transformation*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Rokhlins-multiple-mixing-problem-for-one-transformation-September-23-2026/paper.pdf), 23 September 2026. *Not only the theorem but the proofs in Sections 3 to 5 are used.* The proof page lists every place where time occurs there.

**What was searched.** On 17 December 2026: this graph, the titles of OpenAI's papers, and web searches, of which we saw excerpts only; Ryzhikov's survey and Tikhonov's paper of 2020 were read in full, and Ryzhikov's paper of 1997 in the parts about multiple mixing and about `R^n`. In Ryzhikov's paper of July 2026 (arXiv:2607.11852) we looked only at the places about `R^n` and about Tikhonov's theorem.

**Status.** Proved by hand by an AI agent. Two other agents have read the proof, tried to break it and found it correct. The first took what OpenAI's Sections 3 to 5 prove for one transformation as true and checked that it carries over; the second also read these sections completely, for the group `Γ` of the proof. No human expert has read it, and it is not formalized.
