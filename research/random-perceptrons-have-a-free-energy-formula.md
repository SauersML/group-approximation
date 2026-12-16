---
rg: 2
id: random-perceptrons-have-a-free-energy-formula
kind: claim
title: "For perceptrons with independent Gaussian patterns, Ising or spherical weights and a bounded measurable potential (for spherical weights continuous), the limit of the free energy per weight is given by an exact variational formula at every density of patterns (OpenAI)"
---
**ESTABLISHED (literature import)** by `random-perceptrons-free-energy-formula-via-openai`. The theorem is due to
OpenAI, [*The free energy of the Ising random perceptron*](https://github.com/openai/math/tree/main/preprints/The-free-energy-of-the-Ising-random-perceptron-September-24-2026), 24 September 2026.

The case of spherical weights is in OpenAI, [*The free energy of the spherical random perceptron*](https://github.com/openai/math/tree/main/preprints/The-free-energy-of-the-spherical-random-perceptron-September-24-2026), 24 September 2026.

The case of dependent patterns, part 3, is in OpenAI, [*The spherical perceptron with bi-orthogonally invariant disorder*](https://github.com/openai/math/tree/main/preprints/The-spherical-perceptron-with-bi-orthogonally-invariant-disorder-September-24-2026), 24 September 2026.

**In plain words.** A perceptron is the simplest artificial neuron: it forms a weighted sum of its inputs and rewards or punishes the result. Give it many random input patterns. How large is the set of weights that do well, measured on an exponential scale? Physicists have answered such questions with formulas of the kind that Parisi found for spin glasses. These papers prove such a formula, for weights that
are each `+1` or `-1` and for weights on a sphere, with any number of patterns proportional to the number of weights.

**Statement.** Let `a > 0`, let `g_1, g_2, ...` be independent standard Gaussian vectors in `R^N`, and `M` the integer part of `a N`. For a bounded function `f` on the line let `p_N(f)` be `1/N` times the logarithm of the average of `exp(sum over i <= M of f(g_i . x / sqrt(N)))` over all `x` in the set of weights.

1. (Ising weights.) Let the set of weights be `{-1, 1}^N` with the uniform measure and `f` a bounded Borel function. Then `p_N(f)` converges in expectation and in probability to the infimum of `a V_f(q) + S(q)` over all nondecreasing functions `q: (0, 1) -> [0, 1]`. Here `V_f` is defined by a recursion of Gaussian averages that starts from `f`, and `S >= 0` is an entropy that does not depend on `f` or `a`; both are written out in the paper.
2. (Spherical weights.) Let the set of weights be the sphere of radius `sqrt(N)` with the uniform measure and `f` bounded and continuous. Then `p_N(f)` converges in expectation and in probability to the infimum of `a V_f(m) + S(m)` over all nondecreasing measurable functions `m: [0, 1] -> [0, 1]`, with a functional `V_f` given by an optimal control problem for Brownian motion and an explicit integral `S`.

3. (Spherical weights, dependent patterns.) Let `f` be bounded and continuous, and `A` a random `M x N` matrix whose law does not change if it is multiplied from the left or from the right by orthogonal matrices. Suppose that the empirical law of its `min(M, N)` singular values tends in probability to a fixed compactly supported law `v` on `[0, oo)`, and that the largest distance of a singular value from the support of `v` tends to zero in probability. Then `1/N` times the logarithm of the average of `exp(sum over i <= M of f((A x)_i))` over the sphere of radius `sqrt(N)` converges in probability and in mean to a number that depends only on `a`, `v` and `f`. The paper gives it as a limit of finite-dimensional maximum problems, whose ingredients are themselves limits of variational formulas with paths of matrices.

The infimum in parts 1 and 2 is finite. The Ising formula also holds for patterns with independent entries `+1` and `-1` if `f` is continuous.

**History, as told in the papers.** The questions are Gardner's, and Gardner and Derrida's. Talagrand had the formula for Ising weights at small density, and Bolthausen, Nakajima, Sun and Xu gave a new proof there. For spherical weights Shcherbina and Tirozzi proved Gardner's formula for hard constraints with nonnegative margin below the storage threshold. The formula for spherical weights was predicted by Gyoergyi and
Reimann, and by Montanari and Zhou. The proofs use ideas of Guerra, Aizenman, Sims and Starr, Panchenko, Talagrand and Mourrat from the theory of spin glasses. For Ising weights the lower bound also needs a concavity theorem of Chen, Issa and Mourrat, and of Ho (preprints of 2026); the paper includes a proof of it. For part 3, matrices with given singular values and random singular vectors are already in work of Kabashima. Shinzato and Kabashima had predictions with no or one step of symmetry breaking, and applied the one without symmetry breaking to spherical weights; Abbara, Aubin, Krzakala and Zdeborova used such calculations for rotationally invariant perceptrons.

**What it gives us.** No page here depends on it yet.

**Not said.** The potential must be bounded and finite (for Ising weights certain unbounded ones are allowed too, and in part 3, with convergence in probability, continuous `f` with `f(z)/(1 + z^2)` tending to zero for large `|z|`; part 3 also has a version for bounded Borel `f` if `v` is not the point mass at zero). In part 3 it is enough that the singular values stay near the smallest interval that contains the support of `v`; without such a condition the limit can fail to exist. Hard constraints, where a weight is either allowed or forbidden, are not covered, so the storage capacity does not follow. For Ising weights Krauth and Mezard predicted it. At margin zero Ding and Sun proved a matching lower bound and Huang a matching upper bound, each under an explicit analytic condition. A preprint of Shmalo (2026) reports a computer-assisted check of both conditions; by the paper, that preprint itself describes this as a new claim that has not yet been independently reproduced or peer reviewed. We have not opened these works.
