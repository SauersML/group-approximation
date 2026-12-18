# Continuous mixing actions of ℝⁿ are mixing of all orders

A group acts on a probability space and preserves the measure. Think of the group as time. The action is *mixing* if any two events become independent when one of them is looked at a long time later. It is *mixing of all orders* if this holds for any number of events, looked at at times far from each other.

**The question.** V. A. Rokhlin asked in 1949, for one transformation, whether the first implies the second. For several real times it is a conjecture of V. V. Ryzhikov, who called the case of ℝ² open in 1992. In *Multiple mixing, 75 years of Rokhlin's problem* ([arXiv:2411.07234](https://arxiv.org/abs/2411.07234), 2024, section 3) he writes:

> One can safely conjecture (the author did this more than 30 years ago in one of his publications) that for flows, the Rokhlin problem has positive solution even in the class of R^n-actions.

**The answer is yes,** for every n. For n = 1 this was known: it is a theorem of OpenAI (2026), and the hard part of the proof here is theirs. The search for earlier answers is not finished.

**Why it is interesting.** For two commuting transformations the answer is no, by an example of F. Ledrappier (1978). So what fails for ℤ² holds for ℝ², although ℝ² contains ℤ². What makes the difference is that real time has small steps.

## The theorems

An action is *continuous* if a small time changes each measurable set only by a set of small measure. The probability space is arbitrary. Without continuity the answer is no for n ≥ 2: Ledrappier's action of ℤ² gives an action of ℝⁿ on a product of copies of his system.

1. **ℝⁿ** (`euclidean_space`). Let ℝⁿ act continuously and mixing. For measurable sets A₁, …, A_k and ε > 0 there is a distance R such that for all times v₁, …, v_k with mutual distances at least R, the probability that v_i x lies in A_i for all i differs from μ(A₁)⋯μ(A_k) by less than ε.
2. **Commutative groups** (`commutative_group`). The same holds for every commutative, locally compact, second countable Hausdorff group without a compact open subgroup, for instance ℝ × ℤ^m. In place of R there is a compact set K, and g_i g_j⁻¹ lies outside K for i ≠ j.
3. **Groups of matrices** (`matrix_group`). The same holds for every closed connected subgroup of GL_n(ℝ).

The third theorem bears on a conjecture of A. N. Starkov (Russian Math. Surveys 52:4, 1997, page 790):

> Conjecture. The Rokhlin problem has positive solution for all homogeneous actions of the form (Γ \ G, F), where F is a closed subgroup of G and Γ is a lattice in G.

It covers those F that are connected and isomorphic to a closed subgroup of some GL_n(ℝ), and for them all continuous actions, homogeneous or not.

## The idea

*Real time.*

1. *Blocks.* Suppose mixing of some order fails. OpenAI's proof then finds countably many finite sets of functions, the blocks. Functions of different blocks are orthogonal, time carries blocks to blocks, and one block keeps a fixed correlation with the system.
2. *A small time moves no block.* It moves a function only a little, but a function of another block is far away, because it is orthogonal.
3. *So some block stands still at times that are arbitrarily far away.* The times that fix it form an open subgroup, and this isn't compact.
4. *A block that stands still has no correlation left,* because the action is mixing. This contradicts step 1.

*Matrices.* Times needn't commute here. Blocks can be found as soon as the far times g_i almost commute with small ones.

5. *If conjugation by some g_i g_j⁻¹ is unbounded,* a short time becomes a long one when it is seen from some of the places, and stays short at others. The events at the first places are then independent of the rest, and there are fewer events left.
6. *If all these conjugations are bounded,* their limits are conjugations by invertible matrices c_i in the algebra spanned by the group. After division by c_i the times almost commute with small ones. The c_i may lie outside the group. So the action is first extended to a larger group in which the given one is open and normal, by coinduction, and steps 1 to 4 apply there.

## What this builds on

**What was known.**

* *One real time:* OpenAI, *Rokhlin's multiple-mixing problem for one transformation* (23 September 2026), Theorem 1.1 for one transformation and Corollary 8.1 for one real time.
* *ℝⁿ under further conditions:* Ryzhikov (1991, 1992, 1996, 1997, 2000), on conjugacies within the action, on its joinings, or on its local rank.
* *Extreme failures:* S. V. Tikhonov (2015, 2018, 2020, 2021) showed that continuous actions of ℝⁿ can't fail in the way of Ledrappier's example, nor in a way close to it. His argument is that a continuous function can't jump. Step 2 has the same root.
* *Lie groups:* S. Mozes (Invent. Math. 107, 1992, with an erratum in 119, 1995) proved mixing of all orders for a class that contains the semisimple groups with finite centre. For one real time on homogeneous spaces of Lie groups, the case F = ℝ of his conjecture, Starkov did it in 1993, and B. Marcus in 1978 for horocycle flows.

**Whose ideas these are.**

* *Step 1* is OpenAI's, sections 3 to 5 of their paper. The files in `MultipleMixing` and parts of `Defs`, `LimitLaws`, `Blocks` and `Core` are their Lean code (Apache License 2.0), changed so that time is a group and not one map. Each file says in its head what was changed.
* *Step 5* is the idea of Mozes. Here it is done with the inequality of Cauchy and Schwarz.
* That a closed connected group of matrices is generated by its one-parameter groups goes back to J. von Neumann.
* Lean 4 and Mathlib, with the work of all their contributors.

The list of sources is in `formalization.yaml`. The papers of Rokhlin, Ledrappier and Mozes, of Starkov (1993), of Tikhonov (2015, 2018) and of Ryzhikov (1996) are known to us only from abstracts, reviews and later papers. The paper of Marcus was read only at page 203. We claim no approval by anybody cited here.

## What can be used elsewhere

* `MixingOfAllOrders.tendsto_of_central`: in every locally compact, second countable Hausdorff group without a compact open subgroup, a continuous mixing action is mixing of all orders along times that almost commute with small ones.
* `MixingOfAllOrders.exists_coinduced`: a continuous mixing action of an open normal subgroup, in a second countable group, is a factor of the restriction of such an action of the whole group.
* `MixingOfAllOrders.ContinuousTime.of_generate`: if continuous factors generate the σ-algebra, the action is continuous.

## What is not covered

Noncommutative connected groups that aren't isomorphic to a closed group of matrices, such as the universal covering of SL₂(ℝ); groups with a compact open subgroup, such as discrete groups; the speed of convergence.

AI agents, directed by Sauers, found and formalized the argument and wrote this text. The AI systems used are not named here. No human expert has checked this work.

Released under the Apache License 2.0.
