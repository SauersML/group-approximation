---
rg: 2
id: bose-condensation-for-dilute-hard-spheres
kind: claim
title: "A dilute gas of hard-sphere bosons in dimension three has a Bose-Einstein condensate at some fixed positive temperature, in the limit of infinite volume (OpenAI)"
---

**ESTABLISHED (literature import)** by `bose-condensation-for-dilute-hard-spheres-citation`. The result is OpenAI's, not ours.

Let `N` bosons move on the flat torus of side `L` in dimension three, with energy operator minus the sum of the Laplacians, on symmetric functions that vanish as soon as two particles have distance at most `a > 0`. Let `G` be the canonical equilibrium state `exp(-H/T) / Tr exp(-H/T)` at temperature `T > 0` (units with Boltzmann's constant 1), and `g` its one-particle density matrix, with trace `N`.

**Theorem.** For every `a > 0` there is `r(a) > 0` such that for every density `rho` with `0 < rho < r(a)` there is a temperature `T > 0`, depending on `a` and `rho` only, with

    liminf  <u, g u> / N  >  0      as L -> infinity and N/L^3 -> rho,

where `u = L^(-3/2)` is the constant function of norm one.

**At temperature zero,** an earlier paper: OpenAI, [*Ground-state condensation in the dilute hard-sphere gas*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Ground-state-condensation-in-the-dilute-hard-sphere-gas-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.1. There are absolute constants `e_0 > 0` and `c_0 > 0` such that for `rho a^3 < e_0` and every choice of ground states, also complex ones, the same lower limit is at least `c_0`.
OpenAI's list names a Lean proof of this theorem ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/267.md), statement file `HardSphere.lean`), which we did not run. For the ground states a later paper has, according to its abstract, the leading term of the share outside the condensate, `8/(3√π) · √(rho a^3)`, for density tending to zero after the volume tends to infinity: OpenAI, [*Quantum Depletion and Momentum Distribution in the Dilute Hard-Sphere Bose Gas*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Quantum-Depletion-and-Momentum-Distribution-in-the-Dilute-Hard-Sphere-Bose-Gas-October-5-2026/Quantum-Depletion-in-the-Dilute-Hard-Sphere-Bose-Gas.pdf), 5 October 2026.

**What it does not say.** It does not determine the temperature at which the condensate disappears, and not the size of the condensate. The density must be small.

Source: OpenAI, *Bose-Einstein condensation at positive temperature in the dilute hard-sphere gas*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Bose-Einstein-condensation-at-positive-temperature-in-the-dilute-hard-sphere-gas-October-5-2026
