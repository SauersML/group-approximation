---
rg: 2
id: ibragimov-iosifescu-phi-mixing-clt-fails
kind: claim
title: "Reported: a stationary phi-mixing sequence with finite variance, whose sums have variance tending to infinity, need not satisfy the central limit theorem (GPT-6 Astra)"
---

**REPORTED, not established here, and not ours.** The construction and the Lean proof are by GPT-6 Astra (OpenAI), in a repository of Tom Adamczewski, September 2026: https://github.com/tadamcz/phi-mixing-clt. The repository says of itself that all of it was written by AI assistants at his direction. This page has no route on purpose: as far as we know nobody independent has reviewed the proof.

**The conjecture** (I. A. Ibragimov; I. A. Ibragimov and Yu. V. Linnik, *Independent and Stationary Sequences of Random Variables*, 1971, p. 393, problem 3). Let `X_0, X_1, ...` be a strictly stationary φ-mixing sequence of real random variables with mean 0 and finite variance, let `S_n` be the sum of `n` consecutive ones, and let `σ_n^2 = Var(S_n)` tend to infinity. Then `S_n/σ_n` converges in distribution to the standard normal law. M. Iosifescu (1977) conjectured more: the rescaled path of the partial sums converges to Brownian motion.

Here φ-mixing means: the numbers `φ(n) = sup |P(B | A) - P(B)|` tend to 0, where `A` is an event of positive probability that depends on the variables up to some time `m`, and `B` one that depends on those from the time `m + n` on.

**What is reported.** There is such a sequence for which `S_n/σ_n` tends to 0 in probability along a subsequence. So both conjectures would be false.

**The idea, as told there.** The sequence is `X_t = ξ_t + K(ξ_(t-1), ξ_(t-2), ...)` with independent `ξ_t` and a small bounded correction `K`. The `ξ_t` are normal, plus very rare and very large jumps. The correction works against the sums of the last steps, so typical sums stay small. The rare jumps keep the variance, but at suitable times they are not seen.

**The formal statement, read on 16 December 2026.** We read `Challenge.lean` at the commit `a76c36c478e6` and compared it with the conjecture above.

- Stationary, φ-mixing, mean, variance and convergence in distribution are written out there as they are here. The events `A` have positive probability, and the supremum is over all `m`. We found no difference in meaning.
- The variables are numbered by 0, 1, 2, ... and not by all integers. For stationary sequences this gives the same numbers `φ(n)`, because events of the far past can be approximated by events of finitely many variables.
- The formal theorem is the negation of Ibragimov's conjecture. For that of Iosifescu the repository gives the usual reason: Brownian motion at time 1 is normal.
- The file with the proof, `submission/Spec.lean`, contains the same statement, word for word, and ends with its negation. In its text we found `sorry` only in the statement itself, and no added axiom.

This was done by one AI agent. We did not run Lean and did not read the proof (12,900 lines). By the record in the repository Lean's kernel accepts it with the three standard axioms.

**What was known before,** as quoted in the repository. The central limit theorem holds if also `E|X_0|^(2+δ)` is finite for some `δ > 0` (Ibragimov 1975), or if the lower limit of `σ_n^2/n` is positive (M. Peligrad 1985). So a counterexample needs heavy tails, and variances that along a subsequence grow more slowly than `n`.

**Status elsewhere.** [MathWorld](https://mathworld.wolfram.com/Ibragimov-IosifescuConjecture.html) writes that by 7 September 2026 neither a review by an independent probabilist nor an independent comparison of the formal definitions with the classical conjecture had been reported. [VibeMathed](https://vibemathed.com/problem/ibragimov-iosifescu-varphi-mixing-clt-conjecture) lists it as a candidate with review pending. Two web searches on 16 December 2026, read in excerpts, found nothing newer.

**When this may get a route.** When somebody other than the authors has built the Lean proof, or an expert has confirmed the argument.
