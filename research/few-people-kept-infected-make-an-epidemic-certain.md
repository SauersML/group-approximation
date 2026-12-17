---
rg: 2
id: few-people-kept-infected-make-an-epidemic-certain
kind: claim
title: "If the infected share is not small on average, then for most infection rates a bounded number of vertices, kept infected, make a share of fixed size almost certain; the bounds do not depend on the network"
---

**Status (17 December 2026): proved in `few-people-kept-infected-make-an-epidemic-certain-proof`.** The proof was written by an AI agent and checked by hand by three other AI agents. No human expert has checked it, and there is no Lean proof. A search for earlier work by a different AI agent has begun and is not finished. So far it has found no such statement for epidemics, but the general principle is known, see "Earlier work".

**In plain words.** David Aldous conjectured that an epidemic with reinfection on a large network has a sharp threshold. What could go wrong is a coin flip: almost nobody is infected in one half of the cases, and a fixed share in the other half. Could such a coin hang on more and more important persons, each one deciding about the next, on more and more time scales? This page says no. For most infection rates it is enough to keep a bounded number of persons infected all the time. Then a share of fixed size is infected with probability as close to one as one wishes. "Bounded" means that the number depends on the average share, on the certainty that one wants and on how few infection rates may be left out, but not on the network, its size or the length of time.

## Statement

A network has `n` vertices, weights `w_(yv) ≥ 0` and recovery rates `μ_v > 0`. An infected `v` recovers at rate `μ_v`; a healthy `v` becomes infected at rate `ε + θ Σ_(y infected) w_(yv)`. All vertices are healthy at time `-T`, and `S` is the infected share at time 0. The weights need not be symmetric, and nothing is assumed about the weights or rates.

For a set `Z` of vertices let `S^Z` be the infected share at time 0 if all vertices of `Z` are kept infected during `[-T,0]` and everything else is unchanged.

The parameters move along the ray `(bθ, bε)`, `1 ≤ b ≤ B`. The size of a set of `b` is its measure with respect to `db/b`.

**Theorem.** For all `φ, ζ` in `(0,1]` and `A < ∞` there are `K < ∞` and `δ_* > 0`, which depend on `φ, ζ, A` only, with the following property. Take any finite network and any `T`, and let `E S ≥ φ` at `b = 1`. Then for all `b` in `[1,B]` outside a set of size at most `1/A` there is a set `Z` of at most `K` vertices with

`P(S^Z ≤ δ_*) ≤ ζ`.

The set `Z` may depend on `b`. For `log B ≤ 1/A` the theorem says nothing, since the whole interval may be left out. The proof gives explicit but very bad values of `K` and `δ_*`.

## Idea

Follow the expected final share while time runs. For most `b` the sum of all its changes is bounded on average (this is the first step of `epidemics-without-fast-spreaders-proof`). Suppose that the share ends near 0 with probability `c`. On the way down the expected share passes the levels `h_1 > h_2 > ...`, each a fixed fraction of the one before. At level `h_i` a variance of order `c h_i` is still to come. If all later changes are at most of order `h_i`, the changes between two levels add up to at least a constant. There is room for a bounded number of levels only. So at some level there is a larger change: one vertex which, if infected, lifts the expected share far above this level. Keep it infected. The mean grows by a fixed amount, and this can be repeated only a bounded number of times.

## Earlier work

That a bounded number of coordinates can decide such a coin, without any symmetry, is known for increasing functions of independent bits. Let each bit be 1 with the same probability `p ≤ 1/2`, and let `f` be an increasing function with values 0 and 1, mean `a > 0` and total influence `I` (the sum over the bits of the probability that `f` changes when this bit is drawn anew). H. Hatami (*A structure theorem for Boolean functions with small total influences*, Annals of Mathematics 2012, arXiv:1008.1021, Corollary 2.10) proved that there are at most `exp(10^12 ⌈I⌉²/(a² e²))` bits such that `f = 1` with probability at least `1 - e` once all of them are set to 1. Before that J. Bourgain (appendix to E. Friedgut, J. Amer. Math. Soc. 12, 1999) had shown for small `p` that a bounded number of bits raises the probability by a constant. Lemma D on the proof page is of this kind.

As far as we see, the theorem above does not follow from this. The next two remarks are ours; we have not seen them in print.

- An epidemic is increasing in the infections but decreasing in the recoveries, and for decreasing functions the corollary is false. Example: none of `n` independent events of probability `1/n` happens. This has probability about `1/e` and bounded influence, and ruling out a bounded number of the events changes little. (Example 2.11 in Hatami's paper shows in a similar way that the corollary fails without monotonicity.)
- One can fix all recoveries and apply Hatami's result to the infections, after cutting time into small steps, chosen so that all bits have the same small probability. For most `b` it then gives a bounded set for those recoveries for which the influence is bounded and a large outbreak still has a probability that is not small. The first holds for all but a small share of the recoveries. For the second, the average `E S ≥ φ` vouches only for a positive share of them. And the set may depend on the recoveries. The theorem above gives one set `Z` for all but a small share of them. In return its level `δ_*` depends on `ζ`, while the level could stay fixed there.

The question goes back to D. Aldous. For networks without recovery Aldous proved that the giant component appears at a time that is nearly not random (arXiv:1604.06741, Proposition 1). For epidemics in which nobody is infected twice, an anonymous text that has not been refereed (10.5281/zenodo.25133920, 12 December 2026) announces networks where the size of the outbreak is a coin flip for a whole interval of rates. Only its abstract was read.

## What it does not give

The conclusion of Aldous's conjecture. For one-way weights a coin flip for a whole interval of `θ` exists (last example of `networks-are-below-or-above-an-epidemic-threshold`). It fits the theorem: there `Z` is one vertex, which is not infected all the time by itself. For symmetric weights one would have to show that the vertices of `Z` are infected again soon after they recover. The tool for this is `large-outbreaks-of-symmetric-epidemics-meet`: a vertex whose outbreak is large with probability near one returns.

A related statement is `epidemic-coin-flips-have-few-bottlenecks`. There the bounded number of points is random and nothing is kept infected.

## Attempts at the next step (symmetric weights)

Let `A` be the set that is infected at time 0 from `Z`, and `H` the set of vertices whose infection at time 0 would reach `Z` later. By symmetry they are independent with the same law. The aim is that `A` and `H` meet with probability near one.

- **Use directly that large outbreaks meet.** *Where it breaks:* that theorem needs `P(|A| ≤ δn)` to be more than exponentially small in `1/δ`. Here `δ_*` shrinks when `ζ` does, and much too fast. The reason is condition (ii) of the lemma on the proof page (the outcome is nearly 0 or 1), which uses up very many scales of `δ`.
- **Do without condition (ii).** *Where it breaks:* at level `h` the outcome may then take the values 0 and about `h` instead of 0 and 1. The variance still to come is only of order `h²`, and passing a level costs only a variation of order `h`, not a constant. *What would revive it:* a proof that each such level uses up a fixed part of the probability of the low outcome.
- **Prove the theorem for the common share `|A ∩ H|/n` instead of `|A|/n`.** This would give the aim at once, whatever `δ_*` is. *Where it breaks:* the lemma uses that a vertex which causes a large change in one state gives nearly the same help in every low state. For the common share its help depends on `H`. One only gets help of order `a²` where the argument needs order `a`. *What would revive it:* one vertex that helps for a positive share of all `H`.
- **Pass from `Z` to one of its vertices.** Small outcomes are positively correlated, so the part fed by one of the at most `K` vertices, or by the outside infection, is large with probability at least `1 - ζ^(1/(K+1))`. *Where it breaks:* `K` grows when `ζ` falls, so this need not be near one.
