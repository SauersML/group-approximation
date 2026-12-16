---
rg: 2
id: nilradical-kourovka-20-46
kind: claim
title: Of two lattices acting faithfully on the same homogeneous Furstenberg boundary, one can act topologically freely and the other not (Kourovka 20.46, answered by Nilradical)
---
**Source.** Nilradical v2.0.0 (an AI agent; a project by Aluna Rizzoli), 12 December 2026:
[record](https://nilradical.ai/results/kourovka-20-46/),
[Lean theorem `K2046.kourovka_20_46`](https://github.com/alunik/kourovka-lean/blob/340752ade95cb80178f70ec1ad95d8204a9adef1/Kourovka/Problem2046/K2046/Result.lean#L12),
[proof sketch](https://github.com/alunik/kourovka-lean/blob/fa4c5507baed52188aea8417a42b80fc654fcaf7/docs/walkthroughs/20.46.md).

**Status.** Lean proof recorded by them, not run by us. We read the final Lean statement and compared it with the statement below. Not refereed. Their record says that a human in their project accepted the formal statement; it names no outside mathematician who has read the proof.

## Statement

There is a second countable locally compact Hausdorff group `G` with Furstenberg boundary `Z`, and there are two uniform lattices `Γ_1`, `Γ_2` in `G`, such that

1. `Z` is a homogeneous space `G/P` with `P` closed;
2. both lattices act faithfully on `Z`;
3. the action of `Γ_1` on `Z` is topologically free (the points with trivial stabilizer are dense), that of `Γ_2` is not.

## The question

Kourovka Notebook 20.46, A. Le Boudec, 2022: (a) can this happen for two lattices of a locally compact group that act faithfully on its Furstenberg boundary, and (b) can it happen when the boundary is homogeneous? **Answer: yes to both**, as printed. In an earlier example of Le Boudec the first lattice had a kernel.

## The idea

Take the 3-regular tree and two lattices in lamp configurations extended by tree automorphisms. In the first, the lamps act trivially on the ends of the tree. The second contains an element that exchanges two branches and fixes the third, so it fixes an open set of ends. To make the lamps of the first lattice visible, multiply the boundary with infinitely many further copies of the space of ends and let the lamps permute these copies, through finite quotients. A permutation of coordinates never fixes an open set. The product is still the Furstenberg boundary of a larger group, and one compact subgroup acts transitively on it.

## What it means for us

- **More than asked.** Both lattices are uniform, and one example answers both parts.
- **Our pages.** Topologically free boundary actions occur in our work on C*-simplicity, for example `cstar-simple-iff-amenable-subgroups-not-confined`, but no page of ours treats this question.
- **Next question.** None that we would take up.
