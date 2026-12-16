---
rg: 2
id: random-perceptrons-have-a-free-energy-formula
kind: claim
title: "For perceptrons with independent Gaussian patterns, Ising or spherical weights and a bounded measurable potential (for spherical weights continuous), the limit of the free energy per weight is given by an exact variational formula at every density of patterns (OpenAI)"
---
**ESTABLISHED (literature import)** by `random-perceptrons-free-energy-formula-via-openai`. The theorem is due to
OpenAI, [*The free energy of the Ising random perceptron*](https://github.com/openai/math/tree/main/preprints/The-free-energy-of-the-Ising-random-perceptron-September-24-2026), 24 September 2026.

The case of spherical weights is in OpenAI, [*The free energy of the spherical random perceptron*](https://github.com/openai/math/tree/main/preprints/The-free-energy-of-the-spherical-random-perceptron-September-24-2026), 24 September 2026.

**In plain words.** A perceptron is the simplest artificial neuron: it forms a weighted sum of its inputs and rewards or punishes the result. Give it many random input patterns. How large is the set of weights that do well, measured on an exponential scale? Physicists have answered such questions with formulas of the kind that Parisi found for spin glasses. These papers prove such a formula, for weights that
are each `+1` or `-1` and for weights on a sphere, with any number of patterns proportional to the number of weights.

**Statement.** Let `a > 0`, let `g_1, g_2, ...` be independent standard Gaussian vectors in `R^N`, and `M` the integer part of `a N`. For a bounded function `f` on the line let `p_N(f)` be `1/N` times the logarithm of the average of `exp(sum over i <= M of f(g_i . x / sqrt(N)))` over all `x` in the set of weights.

1. (Ising weights.) Let the set of weights be `{-1, 1}^N` with the uniform measure and `f` a bounded Borel function. Then `p_N(f)` converges in expectation and in probability to the infimum of `a V_f(q) + S(q)` over all nondecreasing functions `q: (0, 1) -> [0, 1]`. Here `V_f` is defined by a recursion of Gaussian averages that starts from `f`, and `S >= 0` is an entropy that does not depend on `f` or `a`; both are written out in the paper.
2. (Spherical weights.) Let the set of weights be the sphere of radius `sqrt(N)` with the uniform measure and `f` bounded and continuous. Then `p_N(f)` converges in expectation and in probability to the infimum of `a V_f(m) + S(m)` over all nondecreasing measurable functions `m: [0, 1] -> [0, 1]`, with a functional `V_f` given by an optimal control problem for Brownian motion and an explicit integral `S`.

The infimum is finite in both cases. The Ising formula also holds for patterns with independent entries `+1` and `-1` if `f` is continuous.

**History, as told in the papers.** The questions are Gardner's, and Gardner and Derrida's. Talagrand had the formula for Ising weights at small density, and Bolthausen, Nakajima, Sun and Xu gave a new proof there. For spherical weights Shcherbina and Tirozzi proved Gardner's formula for hard constraints with nonnegative margin below the storage threshold. The formula for spherical weights was predicted by Gyoergyi and
Reimann, and by Montanari and Zhou. The proofs use ideas of Guerra, Aizenman, Sims and Starr, Panchenko, Talagrand and Mourrat from the theory of spin glasses. For Ising weights the lower bound also needs a concavity theorem of Chen, Issa and Mourrat, and of Ho (preprints of 2026); the paper includes a proof of it.

**What it gives us.** No page here depends on it yet.

**Not said.** The potential must be bounded and finite (for Ising weights the paper also allows certain unbounded ones). Hard constraints, where a weight is either allowed or forbidden, are not covered, so the storage capacity does not follow. For Ising weights Krauth and Mezard predicted it. At margin zero Ding and Sun proved a matching lower bound and Huang a matching upper bound, each under an explicit analytic condition. A preprint of Shmalo (2026) reports a computer-assisted check of both conditions; by the paper, that preprint itself describes this as a new claim that has not yet been independently reproduced or peer reviewed. We have not opened these works.
