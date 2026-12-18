---
rg: 2
id: mixing-actions-of-rn-are-mixing-of-all-orders
kind: claim
title: "Every mixing action of R^n is mixing of all orders, and so is every one of a second countable locally compact abelian group without compact open subgroups"
distinct_from:
  mixing-implies-mixing-of-all-orders: "that is OpenAI's theorem for one transformation and for flows with one real time. Here time has several dimensions, where the statement is false for the lattice Z^2."
  mixing-not-of-order-three-for-square-of-prufer-group: "that is an example where the statement is false, for a discrete group."
---

**For one real time, `n = 1`, this is Corollary 8.1 of OpenAI's paper (2026), stated and proved there. Here it is shown for several real times, `n ≥ 2`.** The proof rests on OpenAI's proof for one transformation. **The structural part, Sections 3 to 5 of their paper, is theirs and is used here for other groups of times.** What is added is a short last step, which for these groups replaces the use of entropy.

**Theorem.** Let `G` be a second countable locally compact abelian group without compact open subgroups; for example `R^n` with `n ≥ 1`, or `R × Z^m`. Let `G` act on a probability space, preserving the measure, so that `g ↦ μ(A ∩ gA)` is continuous for each measurable `A`. Suppose that the action is mixing: `μ(A ∩ gB) → μ(A)μ(B)` for all measurable `A, B` when `g` leaves every compact subset of `G`. Then it is mixing of all orders: for all `k` and all measurable `A_1, ..., A_k`

`μ(d_1A_1 ∩ ... ∩ d_kA_k) → μ(A_1) ... μ(A_k)`

when all differences `d_i - d_j`, `i ≠ j`, leave every compact subset of `G`.

By the structure theorem for locally compact abelian groups the condition on `G` means that `G` contains a closed subgroup isomorphic to `R`. For groups with a compact open subgroup the answer depends on the group: `locally-compact-abelian-groups-mixing-of-all-orders`, and for discrete groups `which-abelian-groups-have-mixing-of-all-orders`.

**A paper.** [Mixing of all orders in continuous time](../papers/mixing-in-continuous-time/mixing-in-continuous-time.pdf), with the proof told once from beginning to end. The theorem for all connected groups has its own page, `continuous-mixing-actions-of-connected-lie-groups`, and its own paper: [Mixing of all orders in connected time](../papers/mixing-in-connected-time/mixing-in-connected-time.pdf).

**The question it answers.** Rokhlin asked in 1949 whether mixing implies mixing of all orders. For actions of `Z²` the answer is no (F. Ledrappier 1978). For several real times the question is V. Ryzhikov's:
- *Stochastic intertwinings and joinings of dynamical systems*, Mat. Zametki 52:3 (1992), 130-140 (in Russian). Page 138 says that Ledrappier settled the matter for `Z²`, and that "for actions of `R²` the question is open". Page 139 conjectures that mixing flows are mixing of all orders.
- *Intertwinings of tensor products, and the stochastic centralizer of dynamical systems*, Sb. Math. 188:2 (1997), 237-263, page 250: "the question for `R²`-flows remains open. The author believes that Ledrappier's actions are not included in a flow."
- *Multiple mixing, 75 years of Rokhlin's problem*, arXiv:2411.07234 (2024), Section 3: the conjecture for all `R^n`.

S. Tikhonov, too, calls it open for every `R^d` (*A violation of multiple mixing close to an extremal*, Trudy Mosk. Mat. Obshch. 82:1 (2021), 205-215, page 206; Trans. Moscow Math. Soc. 2021). We found no answer for `n ≥ 2`.

**A consequence.** A mixing action of `Z^n` that extends to any continuous action of `R^n` is mixing of all orders. For such an extension is itself mixing: let `g_j → ∞` in `R^n`, write `g_j = n_j + r_j` with `n_j ∈ Z^n` and `r_j` in the unit cube, and pass to a subsequence with `r_j → r`. Then `μ(A ∩ g_jB)` and `μ(A ∩ n_j(rB))` differ by at most `μ(r_jB Δ rB) → 0`, and the second one tends to `μ(A)μ(B)`. Also, a mixing action of `Z^n` that extends to a *continuous mixing* action of `R × Z^n` is mixing of all orders, by the theorem for this group. (Without continuity this is false: let `R × Z²` act on the product of copies of Ledrappier's system `L` over `R`, where `r` shifts the copies and `Z²` acts in each of them.)

**What was known before.** *S. Tikhonov excluded the extreme failures and those near them, by an argument that is close to the last step here.* In Ledrappier's example there are a set `A` of measure 1/2 and times `g_j, h_j` for which `A`, `g_jA`, `h_jA` become independent in pairs, while the measure of `A Δ g_jA Δ h_jA` tends to 0 or 1.
- *On the absence of multiple mixing and on the centralizer of measure-preserving actions*, Math. Notes 97 (2015), 652-656: no continuous action of `R^d` has such a set, because `μ(gA ∩ A)` is a continuous function of `g` and would have to jump from 1/2 to 1/4 (Corollaries 2 and 4). **So Ledrappier's action of `Z²` can't be embedded in an action of the plane** (Corollary 5). The same is shown for limits that are close enough to the extreme ones (Corollary 8).
- *Multiple mixing with respect to noncoinciding sets*, Proc. Steklov Inst. Math. 308 (2020), 229-237, Corollary 2.3: the same for any number of different sets. In the extreme case the continuous function `g ↦ μ(gA_1 ∩ A_1)` can take only three values, so it would be constant.
- In the paper of 2021 named above, Corollary 3: for `R^d` such a limit is never closer than 1/16 to the extreme ones. The three values become three disjoint intervals.

The theorem above excludes every failure of mixing of any order. For a failure in general there are no such values between which `μ(gA ∩ A)` would have to jump; what takes their place are the blocks of OpenAI's proof.

*V. Ryzhikov proved the theorem under additional conditions:* when the transformations of the action are isomorphic to each other in a prescribed way (Mat. Zametki 49:6 (1991), 98-106); when the stochastic centralizer is simple (J. Dyn. Control Syst. 2 (1996), 1-19; known to us from its abstract); for "ω-simple" actions of `R^n` (in the paper of 1997 named above, Section 5); and for actions of `R^n` of positive local rank (*Rokhlin's multiple mixing problem in the class of positive local rank actions*, Funct. Anal. Appl. 34:1 (2000), 73-75, Theorem 1). That small times allow small perturbations of a joining, and that this should separate continuous time from discrete time, is an idea of these papers and of the survey.

*For other connected groups:* S. Mozes, Invent. Math. 107 (1992), 235-241, with an erratum in 119 (1995), 399, proved that every mixing action is mixing of all orders for the Lie groups with finite centre whose adjoint representation is a proper map. Among them are the connected semisimple groups with finite centre. `R^n` isn't in this class.

**Continuity is needed.** If one lets `R²` act on the product of copies of Ledrappier's system over `R²/Z²` by co-induction, the action is mixing and not mixing of order 3. But `g ↦ μ(A ∩ gA)` is not continuous for it.

**The reason.** If mixing of some order fails, OpenAI's proof finds a countable family of finite blocks of functions of modulus 1. Time permutes the blocks, and one block keeps a fixed correlation with the system. In a discrete group time can move the blocks around, and this is what happens in Ledrappier's example. But different blocks are orthogonal, so a small time can't carry one block to another. (That a continuous function of time can't jump is how Tikhonov excluded the extreme failures.) So if time is connected, all blocks stand still. A block that stands still has no correlation with a mixing system in the limit.

**What it uses.** OpenAI, [*Rokhlin's multiple-mixing problem for one transformation*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Rokhlins-multiple-mixing-problem-for-one-transformation-September-23-2026/paper.pdf), 23 September 2026. *Not only the theorem but the proofs in Sections 3 to 5 are used.* The proof page lists every place where time occurs there.

**What was searched.** On 17 December 2026: this graph; the titles of OpenAI's papers; arXiv, DataCite, OpenAlex, Math-Net.Ru and GitHub, with the works that cite the papers named here; and general web searches in English and Russian. The papers named here were opened at the places about `R^n`, except where it says otherwise. Later on the same day: Semantic Scholar for works that cite papers named here, the works since September on hexagonmath.org, and MathOverflow. We found no answer for `n ≥ 2`.

**Status.** Proved by hand by an AI agent. Two other agents have read the proof, tried to break it and found it correct. The first took what OpenAI's Sections 3 to 5 prove for one transformation as true and checked that it carries over; the second also read these sections completely, for the group `Γ` of the proof. No human expert has read it, and it is not formalized.
