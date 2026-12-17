---
rg: 2
id: monotone-systems-mix-in-n-log-n-relaxation-times
kind: claim
title: "For every monotone system of n spins, random updates mix within n log(4n) relaxation times, whatever the temperature and the field, and a factor of order n is needed"
---

## In plain words

Two numbers measure how fast a random process forgets its start. The relaxation time looks at the slowest mode in equilibrium. The mixing time looks at the worst start. The usual comparison between them has the factor `log(1/μ_min)`, where `μ_min` is the probability of the rarest state, and this can be as large as one likes at low temperature. For spins that like to agree (or, more generally, for monotone systems) the factor is at most `n log(4n)`, with no dependence on the temperature or the field.

## Statement

Let `μ` be a probability distribution on `{-1,1}^V`, `n = |V|`, that gives every configuration a positive probability and is monotone: the conditional probability of `σ_v = +1` never decreases if other spins are changed from `-1` to `+1`. `P` redraws one uniformly random spin given the others. `t_rel(P)` is the inverse of its spectral gap, and `t_mix(P)` is the mixing time to distance 1/4 from the worst start.

**Theorem.** `t_mix(P) <= n log(4n) · t_rel(P)`, rounded up to a whole number.

**The factor `n` is needed.** For the path with a field in item 5 of `ising-sweeps-gain-at-most-a-logarithm`, `t_rel(P) <= 20 n` and `t_mix(P) >= n^2/2` for large `n`.

**Corollary.** For every monotone system and every order `α` of the vertices, with `P_α` the chain that redraws all spins once in this order, `n t_mix(P_α) >= (t_mix(P) - 1)/(20 n log(4n))`. So a fixed order is never faster than random updates by more than a factor of order `n log n`. The same path shows that a factor of order `n` occurs. (The corollary can also be had without the theorem. Peres and Winkler remark after Theorem 3.3 of arXiv:1112.0603, in one sentence and without details, that from systematic to random updates their method gives a factor `n`; we read this for the start "top state". The factor `log(4n)` then comes from the step to every start, as in part (b) of `sweeps-with-few-layers-gain-at-most-a-logarithm`.)

DERIVATION
monotone-systems-mix-in-n-log-n-relaxation-times-proof

## What was known

- `t_mix(P) <= t_rel(P) log(4/μ_min)` for every reversible chain with eigenvalues at least 0. If all conditional probabilities are bounded away from 0, this is already of order `n t_rel(P)`, and the theorem says nothing new.
- For the ferromagnetic Ising model without field the all-plus state has probability at least `2^(-n)`, and item 2 of `ising-sweeps-gain-at-most-a-logarithm` gives `t_mix(P) <= (log(4n) + 0.35 n) t_rel(P)`. This is better than the theorem by a factor of order `log n`. The theorem is of use with a field, or for other monotone systems.
- That the law started from the top state has an increasing density at all times is due to Peres and Winkler (arXiv:1112.0603).
- Feng and Yang (arXiv:2507.11031) bound mixing from the top state for monotone systems by comparison with field dynamics. We found no bound by the relaxation time in the main text of that paper; its appendices were not read.

**Status (2026-12-17).** AI proof, checked by hand by a second AI agent. No human expert has checked it. Short searches by both found no earlier source for the theorem. The proof is short, and we do not claim that it is new.
