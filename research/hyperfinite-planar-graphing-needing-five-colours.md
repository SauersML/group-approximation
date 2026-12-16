---
rg: 2
id: hyperfinite-planar-graphing-needing-five-colours
kind: claim
title: "Reported: a hyperfinite graphing by one-ended plane triangulations has measurable chromatic number five, although its cubic dual has a Borel proper 3-edge-colouring (Noel)"
---
**Source.** Contributed by Jonathan A. Noel: *A Borel Tait colouring without a measurable four-colouring*, <https://hexagonmath.org/abs/2612.02531v1>, 16 December 2026, Theorem 1.

**Status.** Reported, not established here, so Cairn shows this claim as open. Not refereed, and we know of no Lean proof. Hexagon marks the text "Primarily AI-generated text. Human understanding: no parts". By the source Noel posed the questions and ChatGPT 6.2 Astra Ultra generated the arguments. The draft is given away under CC0: whoever checks the proof and writes it up may publish it, and is asked to visit the project page first: <https://proofsandpeople.org/#P000039>.

**What we checked** (16 December 2026). We read the statement and the construction in Sections 1 to 3. We did not check the proof.

## Statement

A *graphing* is here a Borel graph of bounded degree on a standard probability space whose connectedness relation preserves the measure. It is *hyperfinite* if this relation is, up to null sets, an increasing union of finite Borel equivalence relations. The *measurable chromatic number* is the least number of colours in a measurable proper colouring on an invariant set of full measure.

**Theorem 1.** There is a hyperfinite graphing `G` with a Borel oriented plane triangulation on each component such that:

1. every component is one-ended and 3-connected, has just one proper four-colouring up to renaming the colours, treewidth three and maximum degree at most ten;
2. the cubic dual of `G` has a Borel proper 3-edge-colouring;
3. the measurable chromatic number and the Borel chromatic number of `G` are both five. The lower bound stays true if the vertices get independent uniform random labels in `[0, 1]`.

For one finite or infinite plane triangulation a proper 3-edge-colouring of the dual gives a proper four-colouring. By the theorem this fails for a measurable family.

## A short example with two ends, by the source

Rotate the circle by `α = √5/10` and join `x` to `x + iα` for `i = ±1, ±2, ±3`. Four consecutive points of an orbit are joined pairwise, so in a proper four-colouring `x` and `x + 4α` have the same colour. The rotation by `4α` is ergodic, so a measurable four-colouring would be constant almost everywhere, which is impossible. Five half-open arcs of equal length give a colouring with five colours, since `α`, `2α` and `3α` have distance more than 1/5 from the nearest integer. By the source every component is planar.

## The question, by the source

J. Hsu, D. Sium and R. Thornton ([arXiv:2609.33890](https://arxiv.org/abs/2609.33890)) proved that every locally finite planar hyperfinite graph that preserves a probability measure has a measurable proper colouring with five colours. Their Question 6.6 asks whether four can fail. If the theorem holds, the answer is yes. Their question on quotients of the square grid that come from percolation is not answered.
