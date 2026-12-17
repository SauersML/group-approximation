---
rg: 2
id: cold-ising-mixes-fast-in-every-dimension
kind: claim
root: true
title: "In a box of any dimension d >= 3 with all-plus boundary, Glauber dynamics for the Ising model mixes in polynomial time at low temperature (open, with a draft of a proof)"
distinct_from:
  cold-ising-plus-boundary-mixes-fast-in-dimension-3: "That is the theorem for dimension 3, with a proof that two readers have checked. Here the dimension is arbitrary; the interface then has a step which is itself a rigid surface with a step of its own."
  ising-plus-boundary-mixes-fast-in-higher-dimensions: "That is the whole question, for every temperature. Here the temperature is low, depending on the dimension."
---

**OPEN.** **A written proof exists; nobody but its author has read it.** The draft is `research/artifacts/drafts-1217/cold-ising-mixes-fast-in-every-dimension-draft.md`. It was written by an AI agent. Until a reader has confirmed it, nothing on this page counts as proved.

**In plain words.** A block of minus spins inside a sea of plus spins should disappear in a time that is a power of its side length. At low temperature this is now known in the plane and in space. The claim is that it holds in every dimension.

## Statement

**To be proved.** For every `d >= 3` there are constants `β_0` and `c` such that for each `β >= β_0` there is an `L_0` with the following property. Consider the Ising model on `{1..L}^d` at inverse temperature `β`, with all spins outside equal to plus, and let each spin be drawn anew at rate one from its conditional law given its neighbours. Then the mixing time is at most `L^(cβ)` for all `L >= L_0`.

## The idea

- **A chain of equilibria.** The true dynamics is compared with one in a longer box, whose boundary is plus above and minus below an interface. The boundary is lowered by one site at a time, so each equilibrium is a warm start for the next. Outside the true box the comparison process may be changed at will, and this keeps the interface away from all walls.
- **A step on a step.** While one layer is lowered, the interface has a step. In dimension 4 this step is a surface, and it has a step of its own, which is a random path in a plane. In dimension `d` there are `d - 2` rigid levels and one such path. The boundary is lowered in lexicographic order, so that this picture is exact.
- **One flip at a time.** Removing an excitation can mean to shift a large plate, near which there are always others. The proof shifts it site by site and compares the conditional means of a function after each single flip.

The path in the plane is treated as in `sos-surfaces-without-a-floor-mix-in-polynomial-time-proof` and `cold-ising-plus-boundary-mixes-fast-in-dimension-3-proof`. For dimension 2 the theorem is due to S. Ganguly and R. Gheissari (https://arxiv.org/abs/2611.31180); the use of warm starts and weak Poincaré inequalities is theirs. The description of rigid interfaces by walls is due to R. Dobrushin (1972).

**Status.** The draft was written by an AI agent on 2026-12-17, and nobody else has read it. The search of 2026-12-17 showed no earlier proof: arXiv's own search (32 queries by subject and by author, among them some for all or for higher dimensions), DataCite with the records on Zenodo (8 queries), and web searches. We read the titles, and the abstracts of the closest papers. Not searched: MathSciNet, zbMATH and theses.
