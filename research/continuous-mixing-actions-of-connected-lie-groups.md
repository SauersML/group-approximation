---
rg: 2
id: continuous-mixing-actions-of-connected-lie-groups
kind: claim
title: "Every continuous mixing action of a connected locally compact group is mixing of all orders"
distinct_from:
  mixing-actions-of-rn-are-mixing-of-all-orders: "that is the case of R^n and of other abelian groups, which is used here. Here time needn't commute."
  mixing-implies-mixing-of-all-orders: "that is OpenAI's theorem for one transformation and for one real time."
  linear-groups-for-which-mixing-gives-all-orders: "that is about discrete groups, where the statement is false for most groups. Here time is connected."
---

**For one real time this is Corollary 8.1 of OpenAI's paper (2026). For connected Lie groups with finite centre and closed image under the adjoint map it is a theorem of S. Mozes (1992, with an erratum of 1995).** Here the connected locally compact group is arbitrary. The structural part, Sections 3 to 5 of OpenAI's paper, is theirs, and the first step of the proof is the idea of Mozes.

**Theorem.** Let `G` be a connected locally compact group, for example a connected Lie group. Let `G` act on a probability space, preserving the measure, so that `g ↦ μ(A ∩ gA)` is continuous for each measurable `A`. Suppose that the action is mixing: `μ(A ∩ gB) → μ(A)μ(B)` for all measurable `A, B` when `g` leaves every compact subset of `G`. Then it is mixing of all orders: for all `k` and all measurable `A_1, ..., A_k`

`μ(d_1A_1 ∩ ... ∩ d_kA_k) → μ(A_1) ... μ(A_k)`

when all `d_i^(-1)d_j`, `i ≠ j`, leave every compact subset of `G`.

The same holds for every locally compact group `G` for which `G/G^0` is compact, where `G^0` is the identity component. (If `G` is compact, the statement is empty, since nothing leaves every compact subset.)

**In words.** Rokhlin asked in 1949 whether two-point independence of far places implies independence of any number of far places. *If time is connected, the answer is yes, whatever the group.* For discrete groups it depends on the group. It is no for `Z²` (Ledrappier 1978); for abelian groups and for linear groups the answer is known: `which-abelian-groups-have-mixing-of-all-orders`, `linear-groups-for-which-mixing-gives-all-orders`.

**The first case that shows what is needed.** Let `V` be the Heisenberg group whose centre is a circle: the pairs `(v, z)` with `v ∈ R²` and `z ∈ R/Z`, where `(v, z)(v', z') = (v + v', z + z' + ω(v, v')/2)` and `ω` is the area form. Consider the places `v`, `-v`, `0` for `v → ∞`, and three functions that are multiplied by `e(z)`, `e(z)`, `e(-2z)` when the centre turns by `z`.
- *Twisting says nothing here.* A small time `w` is turned by the far places into the turns `ω(v, w)`, `-ω(v, w)` and `0` of the circle. Together they multiply the product of the three functions by `e(ω(v, w) - ω(v, w)) = 1`. And turns of a circle are not mixing. This is the case that the erratum to Mozes' paper excludes.
- *Commutativity says nothing either,* since the group isn't abelian.
- What decides is that the group is connected: the limit laws of the three places are still invariant under all of `V`, so OpenAI's finite blocks of functions exist, and a small time can't carry one block to another.

**The reason.** Let far places `d_1, ..., d_k` be given. A common factor on the left doesn't matter, so any one of them can be made 1.
1. If conjugation by some `d_i^(-1)d_j` is unbounded, let `d_j = 1`. Then some small time becomes a time of size 1 at some of the places and stays small at `d_j`. So the limit law is invariant under a flow that moves some places and not the others. Such a flow is mixing, unless it only turns a central torus. If it is mixing, the places that move are independent of the others.
2. If all these conjugations are bounded, up to central tori, let `d_1 = 1`. Then up to bounded elements the places lie in one connected subgroup `V` that is abelian up to a central torus.
3. For `V` the limit laws of many far places are as in OpenAI's proof. They give finite blocks of functions of modulus 1. Time permutes the blocks, and one block keeps a fixed correlation with the system. Different blocks are orthogonal, so a small time fixes each block. As `V` is connected, all of `V` does. But `V` isn't compact, and a block that stands still has no correlation with a mixing system in the limit.

**Consequences.**
- *Lattices.* Let `Γ` be a closed subgroup of `G` with `G/Γ` compact. A mixing action of `Γ` that extends to a continuous action of `G` is mixing of all orders. So Ledrappier's action of `Z²`, and every other mixing action of a cocompact lattice that is not mixing of all orders, doesn't extend to a continuous action of `G`.
- *Restrictions.* A closed subgroup of `G` that is not compact, connected or not, acts by a mixing action that is mixing of all orders, whenever `G` acts by a continuous mixing action.

**A paper.** [Mixing of all orders in connected time](../papers/mixing-in-connected-time/mixing-in-connected-time.pdf), with the proof told once from beginning to end.

**The question.** For homogeneous spaces it is a conjecture of A. N. Starkov. Let `G` be a Lie group, `Γ` a lattice in `G`, and let a closed subgroup `F` of `G` act on `G/Γ` by translations.
- *New progress in the theory of homogeneous flows*, [Russian Math. Surveys 52:4 (1997)](https://www.mathnet.ru/eng/rm864), 721-818, page 790: "Conjecture. The Rokhlin problem has positive solution for all homogeneous actions of the form `(Γ \ G, F)`, where `F` is a closed subgroup of `G` and `Γ` is a lattice in `G`." The conjecture appears before in a note of 1993, [Dokl. Akad. Nauk 333:4](https://www.mathnet.ru/rus/dan4992), 442-445, Remark 3.
- D. Kleinbock, N. Shah and A. Starkov, *Dynamics of subgroup actions on homogeneous spaces of Lie groups and applications to number theory*, Handbook of Dynamical Systems 1A (2002), after Theorem 2.3.11, state it for closed *connected* subgroups `F`, and for all quotients of `G` of finite volume by a closed subgroup in place of `G/Γ`.
- For flows, `F = R`, B. Marcus had called it likely (Invent. Math. 46 (1978), 201-209, page 203), and Starkov proved it in the note of 1993.

**The theorem above gives the conjecture for all connected `F`,** in the form of 2002, and for all `F` with `F/F^0` compact. It doesn't settle the conjecture for discrete `F`, for example for `F` isomorphic to `Z²`. For arbitrary actions of connected Lie groups we found the question only as a part of a wider one: S. Tikhonov asks for which topological groups there is a mixing action that is not mixing of order 3 (Trudy Mosk. Mat. Obshch. 82:1 (2021), page 206).

**What was known before.**
- OpenAI, [*Rokhlin's multiple-mixing problem for one transformation*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Rokhlins-multiple-mixing-problem-for-one-transformation-September-23-2026/paper.pdf), 23 September 2026: `G = Z` (Theorem 1.1) and `G = R` (Corollary 8.1).
- S. Mozes, *Mixing of all orders of Lie groups actions*, Invent. Math. 107 (1992), 235-241; erratum 119 (1995), 399: Lie groups with finite centre for which the adjoint representation is a proper map. For a connected group with finite centre this means that its image is closed. Semisimple groups with finite centre are of this kind. The erratum says that the finite centre is needed "to exclude cases where the group `G` has a nontrivial connected compact central subgroup", because the unipotent element that the proof produces may not act ergodically there. It gives no counterexample, and says that A. Stepin pointed out the gap. `R^n`, the simply connected nilpotent groups, and the groups with infinite centre, such as the universal covering of `SL_2(R)`, are not covered.
- V. Ryzhikov, *Multiple mixing, 75 years of Rokhlin's problem*, [arXiv:2411.07234](https://arxiv.org/abs/2411.07234) (2024), Theorem 2.2: if two ergodic flows satisfy the commutation relation of the Heisenberg group and the central flow is weakly mixing, then each of the two flows is mixing of all orders. This is the nearest earlier result to the first case above. It doesn't contain that case, because there the central flow turns a circle and isn't weakly mixing.
- `G = R^n` and other abelian groups: `mixing-actions-of-rn-are-mixing-of-all-orders`, where the history of this case is told.

**What is not settled.** Locally compact groups `G` in general for which neither `G^0` nor `G/G^0` is compact. For `R × Z^n` the answer is yes, by the page on `R^n`; for the product `R × F_2` with a free group we don't know it. For groups with compact identity component the answer depends on the group.

**What was searched.** On 17 December 2026: this graph; general web searches in English and Russian; arXiv, DataCite with Zenodo, and GitHub; and OpenCitations for the works that cite Mozes' paper, its erratum, the Handbook chapter and Starkov's book (by title). We found no proof, neither for all connected Lie groups or connected locally compact groups nor for Starkov's conjecture. Later on the same day we searched Semantic Scholar for works that cite papers named here, the works since September on hexagonmath.org, and MathOverflow, with the same result. OpenAlex is not searched for this yet. The papers named here were read at the places that are quoted.

**Status.** Proved by hand by an AI agent. Two other agents have read the proof completely, independently of each other, tried to break it and found it correct. Both also went through Sections 3 to 5 of OpenAI's paper again, to see where time is used there. No human expert has read the proof, and it is not formalized.
