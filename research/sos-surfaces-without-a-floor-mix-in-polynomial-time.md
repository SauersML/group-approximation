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

P. Caputo, E. Lubetzky, F. Martinelli, A. Sly and F. L. Toninelli, *Dynamics of (2+1)-dimensional SOS surfaces above a wall: slow mixing induced by entropic repulsion*, Ann. Probab. 42 (2014), https://arxiv.org/abs/1205.6884. Their Theorem 1: with a floor at height 0 the mixing time is at least `exp(cL)`. Their Theorem 3: without a floor, for `log L ≤ n ≤ L`, it is `exp(o(L))`; they say that the proof gives `exp(L^(1/2+o(1)))` and that they "would expect the true mixing behavior to be polynomial in L". In November 2026 Ganguly and Gheissari still named the lack of effective upper bounds for these surfaces (https://arxiv.org/abs/2611.31180, introduction).

This is a step towards `ising-plus-boundary-mixes-fast-in-higher-dimensions`.

## The idea

- **Lower the boundary, not the surface.** Hold the boundary at a high level first and lower it by one, *one boundary site at a time*, down to 0. The true dynamics stays below this one. Each stage starts from an equilibrium that differs from the next one by a bounded factor. So one never has to start from a bad surface.
- **One long object.** In between, the boundary has one step, and so has the surface: a line along which the height drops by one. Beginning at a corner makes this line diagonal.
- **A diagonal line is a word.** At low temperature it is a random word in the letters "right" and "down" with rare defects. Given the letters, their order is a uniformly random permutation, which adjacent exchanges mix in polynomial time. The defects come and go almost independently.

**Status.** Proof: `sos-surfaces-without-a-floor-mix-in-polynomial-time-proof`, written by an AI agent on 2026-12-17. A second AI agent, who had not written it, found it correct after small changes, which have been made; no human expert has read it. The search of 2026-12-17 showed no earlier proof: arXiv's own search (32 queries by subject and by author), DataCite with the records on Zenodo (8 queries), web searches, the titles of OpenAI's manuscripts, this repository, and R. Gheissari's list of publications. We read the titles, and the abstracts of the closest papers. Not searched: MathSciNet, zbMATH and theses.
