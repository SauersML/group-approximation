---
rg: 2
id: some-artin-group-has-no-geometric-cat0-action
kind: claim
title: "Some Artin group on 116 generators acts properly and cocompactly on no proper CAT(0) space (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*An Artin group with no geometric CAT(0) action*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/An-Artin-group-with-no-geometric-CAT-0-action-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** There is a Coxeter matrix `M` on 116 generators, with every off-diagonal label in `{2, 3, ∞}`, such that the Artin group `A_M` has no proper and
cocompact action by isometries on a nonempty proper CAT(0) space, in any dimension. The paper writes such a matrix down.

**The question it answers.** Charney asked which Artin groups are CAT(0). The conjecture that all of them are, for finite graphs, is false by this theorem.

**What it gives us.** For Artin groups in general, facts must not be derived from a geometric CAT(0) action. Two facts that would follow from such an action hold for other
reasons: the group is torsion-free with a finite classifying space (`artin-group-k-pi-1-conjecture`) and the word problem is solvable (`every-artin-group-has-solvable-word-problem`).
The obstruction may be useful elsewhere. It sits in the Artin group `T = ⟨a, b, c | aba = bab, bcb = cbc, cac = aca⟩`. `T` itself has a geometric CAT(0) action (Brady and McCammond).
Three braid groups on 40 strands, one glued to each pair of generators, force certain angles between commuting elements of `T` below `π/3`. Two further generators `d, e` make `T` a
centralizer, so that an action of the whole group would give one of `T`.

**What it leaves open.** A proper action that is not cocompact, and weaker forms of nonpositive curvature. The theorem does not speak about them. It also does not decide
whether braid groups on many strands are CAT(0); the paper cites positive results up to seven strands.
