---
rg: 2
id: sk-heat-bath-dynamics-mixing-by-temperature
kind: claim
title: "Zero-field Sherrington-Kirkpatrick heat-bath dynamics mixes with cutoff at a constant times log n for beta < 1, and in time n^(2/3+o(1)) at beta = 1 (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Cutoff throughout the high-temperature Sherrington–Kirkpatrick phase*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Cutoff-throughout-the-high-temperature-Sherrington-Kirkpatrick-phase-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.1.

**Statement.** Let `J` be a random symmetric `n x n` matrix with zero diagonal and independent Gaussian entries of mean 0 and variance `β^2/n` above the diagonal. The Gibbs measure gives `x` in `{-1, 1}^n` a weight proportional to `exp(x^T J x / 2)`. In the heat-bath dynamics each spin has a clock of rate one; when it rings, the spin is drawn anew from its conditional law given the others. The distance to the Gibbs measure is in total variation. Everything holds with probability tending to 1 over `J`, for fixed `β`, as `n -> ∞`.

- *High temperature, `0 <= β < 1`.* There is a number `λ(β) > 0` such that, with `t_n = log n / (2 λ(β))`, the distance from the worst start tends to 1 at time `(1 - ε) t_n` and to 0 at time `(1 + ε) t_n`, for every `ε` in `(0, 1)`. For `0 < β < 1` the spectral gap stays above a positive constant that depends on `β` only: OpenAI, [*A spectral gap throughout the high-temperature Sherrington–Kirkpatrick phase*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-spectral-gap-throughout-the-high-temperature-Sherrington-Kirkpatrick-phase-September-24-2026/main.pdf), 24 September 2026, Theorem 1.1.
- *Critical temperature, `β = 1`.* The time to distance `1/4` from the worst start is `n^{2/3 + o(1)}`: OpenAI, [*Critical mixing in the Sherrington–Kirkpatrick model*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Critical-mixing-in-the-Sherrington-Kirkpatrick-model-September-25-2026/paper.pdf), 25 September 2026, Theorem 1.1. The paper calls the upper bound its contribution. A strong form of the lower bound, already for a start drawn from the Gibbs measure and kept fixed, is in OpenAI, [*Critical slowing down in the Sherrington–Kirkpatrick model*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Critical-slowing-down-in-the-Sherrington-Kirkpatrick-model-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.2.
- *Low temperature, `β > 1`.* Draw a start from the Gibbs measure and keep it fixed. With probability tending to 1 the time to distance `1/4` is more than `exp(n^{1/10000})` and at most `exp(n^{1 - c})` with `c = 1/40000000`: OpenAI, [*Stretched-exponential barriers for typical SK initial states*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Stretched-exponential-barriers-for-typical-SK-initial-states-September-24-2026/paper.pdf), Theorem 1.1, and [*A typical-start upper bound for low-temperature SK Glauber dynamics*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-typical-start-upper-bound-for-low-temperature-SK-Glauber-dynamics-September-24-2026/paper.pdf), Theorem 1, both of 24 September 2026.

If one spin chosen at random is updated in each step, the numbers of steps in the first two items are `n` times these times.

**The question it answers.** How fast local updates reach equilibrium in the three regimes of temperature. Before, for `β < 1/2`, the worst-start mixing time was known to be of order at most `log n` in this clock (Wang), and the spectral gap was known to be bounded below up to a little above `β = 1/2` (Boban, Li and Oveis Gharan). At sufficiently low temperature an exponential lower bound for the worst start is due to Sellke.

**What it gives us.** No page of ours uses these theorems yet.

**What it leaves open.** The true order of the time from a typical start for `β > 1`: the two bounds are far apart, and the second paper says that its exponent is not optimized. The value of `λ(β)`: the first paper calls its rate implicit.
