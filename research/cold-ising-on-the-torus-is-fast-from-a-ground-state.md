---
rg: 2
id: cold-ising-on-the-torus-is-fast-from-a-ground-state
kind: claim
title: "Ising model on the torus of any dimension d >= 2 at low temperature: from all plus or all minus with probability 1/2 each, Glauber dynamics is within eps of equilibrium after time (n/eps)^c, for all large n and exp(-a n) <= eps <= 1, with c depending only on d"
distinct_from:
  cold-ising-mixes-fast-in-every-dimension: "That is a box with plus outside, from the worst start. Here it is the torus, from one particular random start, and no droplet of the wrong phase has to disappear."
  ising-plus-boundary-mixes-fast-in-higher-dimensions: "That is the open question for the box with plus outside, from the worst start, at every temperature below the critical one."
  ising-plus-boundary-mixing-bound-up-to-criticality: "Its remark on the torus has this start at every temperature below the critical one, with a bound that is not polynomial. Here the bound is polynomial and the temperature low."
artifacts:
  - GroupApproximation/Ising/Torus/Defs.lean
  - GroupApproximation/Ising/Torus/Theorem.lean
  - GroupApproximation/Ising/PlusStartPower.lean
---

**Proved, and checked in Lean:** `ColdIsing.Torus.randomStart`.

## In plain words

Below the critical temperature a magnet has two phases, mostly plus and mostly minus. Redrawing one spin at a time takes an exponentially long time to get from one phase to the other, and regions of plus and minus can block each other for very long. The two simplest starts, all plus and all minus, avoid this. Toss a coin, begin with all plus or all minus, and run the dynamics. At low temperature this gives a sample of the equilibrium after a time that is only a power of the side length, in every dimension.

## Statement

A configuration gives each site of `(ℤ/n)^d` a spin, plus or minus. In equilibrium its probability is proportional to `exp(-b k)`, where `k` is the number of pairs of neighbours with unequal spins. So large `b` means low temperature. Each spin is redrawn at rate one from its conditional law, given the other spins. Distances are in total variation.

**Theorem.** For every `d ≥ 2` there are `b₁` and `c` such that for each `b ≥ b₁` there are `a > 0` and `n₀` with the following property. For all `n ≥ n₀`, all `ε` with `exp(-a n) ≤ ε ≤ 1` and all `t ≥ (n/ε)^c`, the law at time `t` of the dynamics started from all plus or all minus, with probability 1/2 each, is within `ε` of the equilibrium.

- **The exponent `c` depends only on `d`.** How large `n` has to be may depend on the temperature.
- The proof gives `b₁ = 8d + 1` and `c = 45d + 38`. We did not try to make them small.
- With `ε = 1/4` the time is at most `(4n)^c`, a power of the number of sites.

**Theorem for the box.** It comes from the same bound that the proof for the torus uses in small boxes. Let `d ≥ 2`, `b ≥ 2 log(128 d²)` and `K ≥ 0`. For all large `L` the dynamics in the box of side `L` with plus outside, started from all plus, is within `L^(-K)` of its equilibrium at all times `t ≥ L^(33d + 12K + 14)`. This is a second theorem, and we know of no printed question that it answers. From the worst start, Gheissari and Sinclair (section 1.1 of the paper below) call it widely conjectured that the time is polynomial; the theorem says nothing about that start. (For dimension 3 at low temperature there is a proof by hand, see `cold-ising-plus-boundary-mixes-fast-in-dimension-3`.) From all plus, version 1 of their paper calls `O(N log N)` single updates conjectured, where `N` is the number of sites. The bound here is a power of `L` with a much larger exponent, so it does not prove that either.

**Stated before.** Version 1 of the paper of R. Gheissari and A. Sinclair (https://arxiv.org/abs/2106.11296, June 2021) stated `Θ(N log N)`, where `N` is the number of sites, for this start on the torus (its Theorem 1.1) and for the box with plus outside, started from all plus (its Theorem 1.5, for `d ≥ 3` at low temperature and for `d = 2` at every temperature below the critical one). Neither bound is in the later versions. Since version 2 (September 2021) the question about the torus is printed as open.

## The idea

- **All plus lies between two processes that are easy to follow.** It is the largest start, so it stays above the equilibrium. In the box it stays below a process in which all spins are frozen at plus and are then freed one at a time. Freeing one spin changes the equilibrium only by a bounded factor, so that process is never far from equilibrium.
- **The torus looks like a small box.** At each site, all plus on the torus has at most the chance of a plus that it has in a box of side of order `log(n/ε)` with plus outside. In the plus phase each site lies in a small region with plus all around it, so the chance of a plus is almost as large there. Two ordered laws whose chances almost agree at every site are close to each other.
- **The plus phase is hard to leave,** and the equilibrium is almost the mean of the plus phase and its mirror image.

The steps, with the names in Lean, are in `cold-ising-on-the-torus-is-fast-from-a-ground-state-lean`.

## What was known

- **The question.** R. Gheissari and A. Sinclair, *Low-temperature Ising dynamics with random initializations* (https://arxiv.org/abs/2106.11296, version 4), study this start at every temperature below the critical one. They prove `N^(1+o(1))` for `d = 2` and `N^O((log N)^(d-1))` for `d ≥ 3`, where `N` is the number of sites. Their times, and those of Helmuth, Perkins and Regts below, count single updates; one unit of time here is about `N` of them. In section 1.4 (section 1.3 in version 2 of September 2021) they name as an open problem "improving the quasi-polynomial bounds of Theorem 1.1 in d≥3 to polynomial, or even N^{1+o(1)} bounds". The theorem above answers "polynomial" at low temperature. It does not reach the critical temperature, and for `d = 2` their bound is stronger.
- **How far the step goes.** At low temperature they already have `exp(C (log N)^(d-2) log log N)` for `d ≥ 3` (Remark 3.6). For `d = 3` this is `N^O(log log N)`, so what is removed there is a factor `log log N` in the exponent.
- **More is conjectured.** The same Remark 3.6 (at the end of section 3.3) says that the mixing time of a box with plus outside is conjectured to be polynomial in its side, and that this would give `O(N polylog(N))` from this start.
- **A wider question.** T. Helmuth, W. Perkins and G. Regts (https://arxiv.org/abs/1806.11548, version 4, section 7.3) conjecture `O(n log n)` steps (in their notation) from a random ground state, and pose as an open problem that this is an efficient sampling algorithm for the Potts model below the critical temperature. The theorem is about their case of two spin values, at low temperature, for `d ≥ 2` and `ε ≥ exp(-a n)`. Their own algorithm on the torus has a range of the same form (Theorem 1.3).
- **A general criterion.** P. Smolarova, *Rapid mixing beyond worst-case initialisation* (thesis, Oxford 2026, https://doi.org/10.5287/ora-6r9mxqbob), puts the method of Gheissari and Sinclair into a general form (Theorem 1.5). In the words of the abstract: "subject to low escape probability from a phase, local mixing, and a weak spatial mixing condition, the Glauber dynamics mixes in polynomial time" from the extreme state of the phase, or from a random mixture of such states. The theorem is stated for the random-cluster model; by Section 3.1.3 the same proof works for other monotone models. The thesis applies it to random graphs, and we found no statement in it about the Ising model on a lattice. Word for word the theorem does not cover the torus: Key Property 1 asks for an escape probability that is exponentially small in the number of edges, and on the torus it is exponentially small only in `n^(d-1)`. Still, the proof here has the same three ingredients. Local mixing there (Key Property 3) names no start, and the proof of Theorem 1.5 uses it only for the chain that begins in the extreme state. The bound behind the theorem for the box above is of this kind. Gheissari and Sinclair already foresee such an input. Their Theorem 3.1 needs only a bound from all plus; they put in known bounds from the worst start. For `d ≥ 3` and low temperature these (Remark 3.6) are not polynomial in `n` for boxes with sides of order `log n`. Their condition (3.1) asks for an exponential rate at all times. The bound here does not give that, but the proof needs it only at one time. So what is added here is mainly the bound for the box from all plus; the way from the box to the torus is that of Gheissari and Sinclair. *Four AI agents read parts of the thesis: the abstract, large parts of Chapter 1, Section 3.1, Chapter 7, and the overviews and closing proofs of Chapters 4 to 6. Three of them searched the whole text for lattices. Nobody here has read its long proofs.*
- **Dimension two, box with plus outside.** S. Ganguly and R. Gheissari (https://arxiv.org/abs/2611.31180, Lemma 3.9) have a polynomial bound from all plus at every temperature below the critical one. At low temperature F. Martinelli and F. L. Toninelli (https://arxiv.org/abs/0905.3040, Corollary 1.9) are much faster than a power of `L`: `exp(c (log L)^δ)` for every `δ > 0`.
- **Other algorithms.** Sampling this model in polynomial time is not new. Helmuth, Perkins and Regts do it at low temperature, also for the Potts model, in regions of the lattice (Theorem 1.2) and on the torus (Theorem 1.3). For the Ising model they recall (section 1.1.1) that M. Jerrum and A. Sinclair, with D. Randall and D. Wilson, and later H. Guo and M. Jerrum have algorithms for general graphs. The theorem is only about the dynamics that redraws one spin at a time.

The comparison of the torus with a small box, and weak spatial mixing within a phase, are due to Gheissari and Sinclair. They prove the latter at every temperature below the critical one; here it is proved from contours, at low temperature. Adding the sites one at a time, with a weak Poincaré inequality at each step, is the plan of Ganguly and Gheissari; here the inequality comes from contours, which is why the temperature has to be low. They name earlier uses of this plan (section 2.1): by L. Lovász and M. Simonovits (1993) for sampling from convex bodies, and by A. El Alaoui, R. Eldan, R. Gheissari and A. Piana (https://arxiv.org/abs/2311.06171) for the random field Ising model in `ℤ^d`, `d ≥ 2`. We did not open these two papers.

## What this does not give

- Temperatures between the low-temperature range and the critical one.
- Errors below `exp(-a n)`. For these the small boxes would be larger than the torus.
- Other starts. From the worst start the time on the torus is known to be exponential in `n^(d-1)` at every temperature below the critical one; Gheissari and Sinclair (introduction) cite A. Pisztora (1996) and T. Bodineau (2005) for this.
- A bound like `N^(1+o(1))`, and models other than the Ising model.

## Status

The theorem is `ColdIsing.Torus.randomStart` in `GroupApproximation/Ising/Torus/Theorem.lean`, and its statement is `ColdIsing.Torus.RandomStart` in `GroupApproximation/Ising/Torus/Defs.lean`. The theorem for the box is `ColdIsing.PlusStart.tv_plus_start_pow`. Lean has checked both, without `sorry` and with only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The proof was found and formalized by AI agents. No human expert has read it.

**Search.** On 17 December 2026 we looked for an earlier polynomial bound for `d ≥ 3` at low temperature, for the torus from this start and for the box from all plus. Apart from what version 1 of Gheissari and Sinclair's paper stated (see "Stated before"), we found none. We searched the web, MathOverflow and zbMATH, read parts of Smolarova's thesis, and went through the works that OpenAlex lists as citing Gheissari and Sinclair or Helmuth, Perkins and Regts. In zbMATH and OpenAlex we judged most works by title only. The thesis is open in Oxford's archive: https://ora.ox.ac.uk/objects/uuid:1f8b2d81-06c4-4fb4-8e6a-bc0a4d24d08b (read there on 17 December 2026). MathSciNet and Google Scholar could not be searched. The works that cite N. Sugimine's paper on the box (J. Math. Kyoto Univ. 42, 2002) were looked up in Semantic Scholar, but not yet in OpenAlex. So we can say that we found no other such bound, not that there is none.
