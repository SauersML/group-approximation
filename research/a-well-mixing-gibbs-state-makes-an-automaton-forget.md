---
rg: 2
id: a-well-mixing-gibbs-state-makes-an-automaton-forget
kind: claim
title: "An automaton with positive rates that has one stationary Gibbs measure with strong spatial mixing forgets every start exponentially fast; on a line every stationary Gibbs measure of finite range will do"
---

**Setting.** A probabilistic cellular automaton on `Z^d` with a finite alphabet, a finite neighbourhood and one rule `phi > 0` for all places; given the time before, the new letters are independent.

**Theorem.** Suppose the automaton has a stationary measure `mu` that is a Gibbs measure with bounded potentials and
- `d = 1` and the interaction has finite range, or
- `d` is arbitrary, the interaction is between nearest neighbours, with one symmetric pair potential for all edges and one site potential, and `mu` has strong spatial mixing (in all finite sets, or in all unions of large cubes).

Then for every start the relative entropy with respect to `mu` on a finite set `J` is after `t` steps at most `a^t · |J + [-ct, ct]^d| · log(1/p)`, with `a < 1`, a constant `c`, and `p = min phi`. So `mu` is the only stationary measure, translation invariant or not, and every start is forgotten exponentially fast.

**Corollary.** An automaton on `Z` with positive rates and a stationary measure that is a Markov chain of some order forgets every start exponentially fast.

**What it says about memory in noise.** An automaton on a line with positive rates that keeps a bit for ever, like the one of Gács (1986), has no stationary measure that is a Gibbs measure of finite range. In the plane no phase of Toom's rule with small noise of positive rates is a nearest-neighbour Gibbs measure as above.

**Credit.** I. Marcovici and S. Taati, *Positive-rate PCA and IPS with stationary Bernoulli measures are rapidly forgetful* (https://arxiv.org/abs/2605.16904, version of 10 December 2026), prove this for product measures, by the same method: fresh letters destroy relative entropy everywhere, and only the boundary lets some in. They expect their proof to extend to stationary high-temperature Gibbs measures, and ask what holds for stationary Gibbs measures in general. Added here is one step, which uses the block factorization of relative entropy of P. Caputo and D. Parisi (https://arxiv.org/abs/2004.10574, Theorem 2.3).
Older relatives: F. Martinelli and E. Olivieri, *Approach to equilibrium of Glauber dynamics in the one phase region II*, Comm. Math. Phys. 161 (1994), for reversible systems in continuous time; H. Künsch (1984) and P. Dai Pra, P.-Y. Louis, S. Roelly (2002): if one translation invariant stationary measure is Gibbs, all of them are Gibbs for the same potential. These are cited from Marcovici and Taati, not read here.
We found no earlier source for the statement, in a few searches that showed excerpts only. **It is not claimed as new**; the authors named above may well know it.
