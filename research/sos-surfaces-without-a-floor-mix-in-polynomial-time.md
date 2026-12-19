---
rg: 2
id: sos-surfaces-without-a-floor-mix-in-polynomial-time
kind: claim
title: "At low temperature, a discrete surface over an L by L square with boundary height 0 and no floor comes to equilibrium in a time polynomial in L (solid-on-solid model in 2+1 dimensions)"
distinct_from:
  ising-plus-boundary-mixes-in-polynomial-time: "That is the theorem of Ganguly and Gheissari on the Ising model in the plane, where the interface is a curve. Here the interface is a surface."
---

**In plain words.** Over each cell of a square board stands a stack of blocks, and neighbouring stacks like to have equal heights. At the edge of the board the height is held at 0. At random times a stack looks at its neighbours and chooses its height anew. Start with all stacks as high as allowed. How long until the surface looks as if it had always been there? At low temperature the answer here is: at most a power of the side length `L`. This is a contrast to the same surface above a floor at height 0, where the time is exponential in `L`.

## Statement

Let `Λ = {1..L}^2`, `β > 0` and `n ≥ 1`. Give a height function `η` from `Λ` to `{-n..n}` a probability proportional to `exp(-β Σ |η_x - η_y|)`, the sum over all pairs of neighbours that meet `Λ`, with `η = 0` outside `Λ`. In the heat-bath dynamics each site has a clock of rate one; when it rings, the height is drawn anew from its conditional law given the others.

**Theorem.** There are absolute constants `β_0` and `c` such that for `β ≥ β_0`, all `L ≥ L_0(β)` and `log L ≤ n ≤ L` the mixing time (worst start, distance `1/4` in total variation) is at most `L^(cβ)`.

If one counts single updates instead of continuous time, the bound is multiplied by about `L^2`, so it stays polynomial.

## Where the question comes from

P. Caputo, E. Lubetzky, F. Martinelli, A. Sly and F. L. Toninelli, *Dynamics of (2+1)-dimensional SOS surfaces above a wall: slow mixing induced by entropic repulsion*, Ann. Probab. 42 (2014), https://arxiv.org/abs/1205.6884. Their Theorem 1: with a floor at height 0 the mixing time is at least `exp(cL)`. Their Theorem 3: without a floor, for `log L ≤ n ≤ L`, it is `exp(o(L))`; they say that the proof gives `exp(L^(1/2+o(1)))` and that they "would expect the true mixing behavior to be polynomial in L". F. Toninelli (*(2+1)-dimensional interface dynamics*, Proc. ICM 2018, https://arxiv.org/abs/1711.05571, p. 18) calls the bound `exp(L^(1/2+o(1)))` "rather poor". Open problem 3.6 there (p. 22) asks: if the surface at low temperature starts at height `L` everywhere, are all heights below `L/2`, with high probability, after a time polynomial in `L`? It follows directly on the theorem about the surface with a floor at height 0, and does not say whether a floor is meant. In November 2026 Ganguly and Gheissari still named the lack of effective upper bounds for these surfaces (https://arxiv.org/abs/2611.31180, introduction).

This is a step towards `ising-plus-boundary-mixes-fast-in-higher-dimensions`.

## A corollary: the surface comes down from height L, with or without a floor

**Corollary.** There are absolute constants `β_0`, `c` such that the following holds for `β ≥ β_0` and `L ≥ L_0(β)`. Take the solid-on-solid model on `{1..L}^2` with boundary height 0. The heights are the integers in an interval that contains 0 and `L`; it may or may not have a lowest and a highest element. In particular there may be a floor at 0. Each height is drawn anew at rate 1 from its conditional law, and all heights are `L` at time 0. Then at time `L^(cβ+4)`, with probability at least `1 - 2/L`, all heights are

- below `L/2`, and even
- at most `3 log L`.

**What it answers.** F. Toninelli, *(2+1)-dimensional interface dynamics*, Proc. ICM 2018, https://arxiv.org/abs/1711.05571, Open problem 3.6 (`ε` is `1/L`): "Take the Glauber dynamics for the (2+1)-d SOS model at low temperature, with initial condition `εh_x = 1` for every `x ∈ Λ_ε`. Is it true that, for some `N < ∞`, at time `t = 1/ε^N` all rescaled heights `εh_x(t)` are with high probability lower than, say, 1/2 [...]?" The corollary says yes, with a floor and without one, for sufficiently low temperature, with an `N` that depends on the temperature. (The box there is `{0..1/ε}^2`, with one more place on each side. The proof is the same, with `L+1` in place of `L` except in the starting height.)

With a floor at 0 the mixing time is exponential in `L` (Caputo, Lubetzky, Martinelli, Sly and Toninelli, https://arxiv.org/abs/1205.6884, Theorem 1). There is no contradiction: their lower bound comes from the *rise* from height 0 to the equilibrium height, about `(1/4β) log L`. The corollary only bounds the heights from above. It does not say that the surface started at `L` reaches equilibrium.

**Earlier work.** Caputo and others already bring the surface down from the ceiling level by level, by lowering a floor and a ceiling together in steps of `(log L)/2` (Section 6.3). There each step takes a time `exp(O(βL))`.

The proof is section 8 of `sos-surfaces-without-a-floor-mix-in-polynomial-time-proof`.

**Status of the corollary.** The argument was found by one AI agent, and checked and written out by a second one, on 2026-12-18. The paragraph on heights above `b` is by the second agent and was checked by the first. A third AI agent, who had written no part of it, read the text and found it correct, taking Proposition 3 and (4) as given. No human expert has read it, and it is not checked in Lean. It rests on the proof of the theorem on this page. A search on 2026-12-18 found no earlier answer to this problem: the works that OpenCitations and OpenAlex list as citing Toninelli's paper were read by title, and two web searches were made in the words of the problem.

## The idea

- **Lower the boundary, not the surface.** Hold the boundary at a high level first and lower it by one, *one boundary site at a time*, down to 0. The true dynamics stays below this one. Each stage starts from an equilibrium that differs from the next one by a bounded factor. So one never has to start from a bad surface.
- **One long object.** In between, the boundary has one step, and so has the surface: a line along which the height drops by one. Beginning at a corner makes this line diagonal.
- **A diagonal line is a word.** At low temperature it is a random word in the letters "right" and "down" with rare defects. Given the letters, their order is a uniformly random permutation, which adjacent exchanges mix in polynomial time. The defects come and go almost independently.

**Status.** Proof: `sos-surfaces-without-a-floor-mix-in-polynomial-time-proof`, written by an AI agent on 2026-12-17. A second AI agent, who had not written it, found it correct after small changes, which have been made. On 2026-12-18 another AI agent, who had not seen it before, read it from beginning to end, except section 8, a corollary that was added later, with the convergence of the cluster expansion, and found no gap. No human expert has read it, and it is not checked in Lean. The search of 2026-12-17 showed no earlier proof: arXiv's own search (32 queries by subject and by author), DataCite with the records on Zenodo (8 queries), web searches, the titles of OpenAI's manuscripts, this repository, and R. Gheissari's list of publications. We read the titles, and the abstracts of the closest papers. A second search on 2026-12-17 and 2026-12-18 covered zbMATH, arXiv's own search in the words of the theorem, Zenodo, the titles on hexagonmath.org, and, by title, the works that OpenCitations and OpenAlex list as citing the main earlier papers. It showed no earlier proof either. On 18 December 2026 we also looked for theses on this question, by title at DataCite and with five web searches, and found none that answers it; theses that neither of these shows are not covered. Not searched: MathSciNet and Google Scholar. MathOverflow was searched as well, on 2026-12-18, and showed no earlier proof.
