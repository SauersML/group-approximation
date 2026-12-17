---
rg: 2
id: cold-ising-plus-boundary-mixes-fast-in-dimension-3
kind: claim
root: true
title: "At low temperature, Glauber dynamics for the Ising model in a cube of side L with all-plus boundary mixes in a time polynomial in L (open, with a draft of a proof)"
distinct_from:
  ising-plus-boundary-mixes-in-polynomial-time: "That is dimension 2 at every temperature, a theorem of Ganguly and Gheissari with older results."
  ising-plus-boundary-mixes-fast-in-higher-dimensions: "That is the open question for every dimension from 3 on and every temperature. This page is dimension 3 at sufficiently low temperature."
  sos-surfaces-without-a-floor-mix-in-polynomial-time: "That is a model of the interface alone, without bubbles and overhangs. It is used in the proof."
---

**OPEN.** There is a draft of a proof, but it is not confirmed. Until it is, nothing on this page counts as proved.

**In plain words.** Each point of a cube of side `L` carries a plus or a minus, and neighbours like to agree. The outside is held at plus. Start with minus everywhere inside and let each point, at random times, look at its neighbours and choose its sign anew. When it is cold, how long does it take until the inside has forgotten its start? The expected answer: at most a power of `L`, so the minus region does not get stuck.

## Statement

**To be proved.** There are absolute constants `β_0` and `c` with the following property. Consider the Ising model on `{1..L}^3` at inverse temperature `β ≥ β_0`, with all spins outside equal to plus. Let each spin be drawn anew at rate one from its conditional law given its neighbours. Then for all `L ≥ L_0(β)` the mixing time (worst start, distance `1/4` in total variation) is at most `L^(cβ)`.

## Where the question comes from

It is Question 1 of D. Levin, Y. Peres and E. Wilmer, *Markov Chains and Mixing Times*, asked there for the square grid, in dimension 3. Lubetzky, Martinelli, Sly and Toninelli (https://arxiv.org/abs/1012.1271, section 1.3) write that in any fixed dimension the mixing time with plus boundary is believed to be polynomial in the side length at any temperature. For large `β` they report `exp(L^(d-2+o(1)))` as the best upper bound in dimension `d ≥ 3`, so `exp(L^(1+o(1)))` in dimension 3. The book names N. Sugimine (2002) for the best bounds in these dimensions. R. Gheissari and A. Sly (https://arxiv.org/abs/2605.08052, section 1.2, May 2026) call the polynomial bound in `Z^d` a long-standing open problem. More on the history is on `ising-plus-boundary-mixes-fast-in-higher-dimensions`.

**What this would not give.** Theorem 3 of Gheissari and Sly describes how the dynamics from a random start with many plus spins finds the plus phase, in any dimension, if the mixing time with plus boundary is at most `C exp((log L)^C)` with one `C` for all `β > β_0` and all `L ≥ 1` (their Assumption 1.2). The statement here has the exponent `cβ` and needs `L ≥ L_0(β)`. So it would not prove that assumption in dimension 3.

## The idea of the draft

- **Send a flat interface through the cube.** Take a box that is a little higher and deeper than the cube. Hold its sides at plus above some level and at minus below, and lower this level slowly from above the cube to below it. The true dynamics always has at least as many plus spins. The interface starts above the cube and leaves below it, so it never feels a wall. This matters: for the surface model with a floor the time is exponential in `L` (Caputo, Lubetzky, Martinelli, Sly and Toninelli, https://arxiv.org/abs/1205.6884, Theorem 1), and one has to expect the same near a wall here.
- **One side column at a time.** Then each stage starts from an equilibrium that differs from the next only by a bounded factor. One never has to deal with a bad start, only with typical interfaces that have a single step.
- **Three kinds of things relax one after the other.** Bubbles of the wrong sign, and the small walls on the interface, are born and die almost independently. The step, a diagonal line across the interface, is a random word in the letters "right" and "down" with rare defects, as in `sos-surfaces-without-a-floor-mix-in-polynomial-time`.

**Status.** The draft was written by an AI agent on 2026-12-17 and is kept in `notes/cold-ising-plus-boundary-in-dimension-3-draft.md`. Two other AI agents read its first version independently. Both found the same gap, and they found the rest right after small changes. *The gap:* In section 4, the influence of the ends of the box on the law of the interface was bounded for each single interface by a small multiple of the size of its large groups of walls. This is false: an interface that runs along an end over a large square gains a factor that grows with the area of the square, not with its edge. The repair, now Lemma 6, does not look at single interfaces. It uses the FKG inequality to show that interfaces far from their level are rare. Both readers proposed a repair of this kind. One of the two readers has read the repaired version and finds it correct, but the repair follows that reader's own proposal; the other reading is not finished. So it has not been confirmed. No human expert has read it.

We found no earlier proof in six web searches on this question and on surfaces (2026-12-16 and 17), the titles of OpenAI's manuscripts, this repository, and R. Gheissari's list of publications. This is weak evidence: S. Ganguly's list could not be read, arXiv itself was not searched, and the papers named here were read only in part.
