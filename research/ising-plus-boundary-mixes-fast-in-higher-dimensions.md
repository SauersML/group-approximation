---
rg: 2
id: ising-plus-boundary-mixes-fast-in-higher-dimensions
kind: claim
root: true
title: "In dimension 3 and higher, with all-plus boundary, Glauber dynamics for the Ising model in a box of side L mixes in a time polynomial in L at every temperature (open; a question of Levin, Peres and Wilmer for the plane)"
distinct_from:
  ising-plus-boundary-mixes-in-polynomial-time: "That is dimension 2, a theorem of Ganguly and Gheissari with older results. This page is about dimension 3 and higher."
  cold-ising-plus-boundary-mixes-fast-in-dimension-3: "That is dimension 3 at sufficiently low temperature, for which there is a proof. This page asks for every dimension from 3 on and every temperature."
  sos-surfaces-without-a-floor-mix-in-polynomial-time: "That is a theorem about a model of the interface alone, without bubbles and overhangs, in the case of a surface over a square."
---

**OPEN.** This is the question of D. Levin, Y. Peres and E. Wilmer, *Markov Chains and Mixing Times* (second edition 2017, Chapter 26, Question 1), with "square grid" replaced by a box in dimension `d ≥ 3`. The book mentions these dimensions only for the known upper bounds. For dimension 3 at sufficiently low temperature there is a proof, see `cold-ising-plus-boundary-mixes-fast-in-dimension-3`. Open are dimension 4 and higher at low temperature, and in every dimension from 3 on the temperatures between that range and the critical one.

## Statement

Let `d ≥ 3` and `β > 0`. Consider the Ising model in `{1..L}^d` at inverse temperature `β` with all spins outside equal to plus, and the dynamics in which each spin is drawn anew from its conditional law at rate one. Is there a constant `C = C(d,β)` such that the mixing time is at most `L^C` for all `L ≥ 2`?

## Who asked

- Lifshitz (1962) predicted that a droplet of minus shrinks like a surface moving by its mean curvature, in a time of order `L^2`. Huse and Fisher (Phys. Rev. B 35, 1987) are cited for the consequences for the dynamics.
- That the mixing time is polynomial in `L` in every fixed dimension and at any temperature is stated as a belief by Lubetzky, Martinelli, Sly and Toninelli (https://arxiv.org/abs/1012.1271, section 1.3). Caputo and the same authors call it a long-standing conjecture (https://arxiv.org/abs/1205.6884, section 1.3). They name no person for this form. R. Gheissari and A. Sly (https://arxiv.org/abs/2605.08052, section 1.2, May 2026) call it a long-standing open problem in `Z^d`.

## What is known

- **High temperature:** below the critical `β` the mixing time is of order `log L`; the needed decay of correlations up to the critical point is due to J. Ding, J. Song and R. Sun (2022). We cite this from memory and have not checked it.
- **Low temperature, dimension 3:** for large `β` and `L ≥ L_0(β)` the time is at most `L^(cβ)`, see `cold-ising-plus-boundary-mixes-fast-in-dimension-3`. The proof was written by an AI agent and checked by two others; no human expert has read it. With one constant `C` for all large `β` and all `L` it is at most `C exp(C (log L)^2)`, see `cold-ising-in-dimension-3-mixes-fast-uniformly`; that proof was checked by one other AI agent.
- **Low temperature, dimension 4 and higher:** for large `β` the best bound that we found reported is `exp(L^(d-2+o(1)))` (in the introduction of https://arxiv.org/abs/1012.1271; the book refers to N. Sugimine, 2002). A draft of a proof of a polynomial bound, in which a reader found five gaps, is at `cold-ising-mixes-fast-in-every-dimension`.
- **Zero temperature:** `L^2` up to logarithms, by P. Caputo, F. Martinelli, F. Simenhaus and F. Toninelli in dimension 3 (https://arxiv.org/abs/1007.3599) and by H. Lacoin in every dimension (https://arxiv.org/abs/1102.3466).
- **Dimension 2:** solved, see `ising-plus-boundary-mixes-in-polynomial-time`.

## Attempts

**1. Lower the interface by one level, one boundary site at a time (2026-12-17; works in dimension 3 for large `β`).** From the worst start, all minus, compare with a box that is a little higher and deeper and has plus above a level `h` on its sides and minus below. Lower `h` by one, one side column at a time. Each stage starts from an equilibrium with a bounded density with respect to the next, so only a weak Poincaré inequality is needed, for an interface with a single step, never a bound for bad starts. For the surface model without bubbles and overhangs (solid-on-solid, no floor) this is carried out in `sos-surfaces-without-a-floor-mix-in-polynomial-time`; a second AI agent has read that proof and found it correct. For the Ising model in dimension 3 it is carried out in `cold-ising-plus-boundary-mixes-fast-in-dimension-3`.

*What had to be added for the Ising model.*

- The interface is a surface with walls, and walls shift what they enclose. The gas of contours is replaced by Dobrushin's groups of walls, with a gap that is uniform also near tall thin pillars.
- Shifting a plate of the interface by one level meets bubbles along the whole plate, about `(log L)^2` of its sites. One cannot ask that there are none, since this costs more than any power of `L`. The proof shifts the plate site by site and compares conditional means after each site.
- The floor must be kept away: near a wall the interface is pushed off, and then the time is exponential in `L`. A distance of order `log L` is enough. In the last stage the interface leaves the box downwards.

*Where the method stops.* In dimension 4 and higher the step on the interface is itself a rigid surface with a step of its own, not a random line. For this there is a draft of a proof, an induction over these levels, in which a reader found five gaps that are not repaired yet: `cold-ising-mixes-fast-in-every-dimension`. And it is a low-temperature method. Between the critical temperature and the range of the expansions, in particular where the interface in dimension 3 may be rough, it says nothing.
