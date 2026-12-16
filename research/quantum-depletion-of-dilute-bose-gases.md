---
rg: 2
id: quantum-depletion-of-dilute-bose-gases
kind: claim
title: "In the ground states of a dilute gas of hard-sphere bosons the fraction of particles outside the condensate is (8/(3 sqrt(pi))) sqrt(rho a^3) to leading order, with the infinite-volume limit taken first (OpenAI)"
distinct_from:
  bose-condensation-for-dilute-hard-spheres: "That page says that a condensate exists at a positive temperature. This one computes the fraction outside the condensate in the ground states, to leading order in the density."
---

**ESTABLISHED (literature import)** by `quantum-depletion-of-dilute-bose-gases-citation`. The result is OpenAI's, not ours.

Fix `a > 0`. Take `N` bosons on the torus of dimension three and side `L`, whose distances must be larger than `a`, with energy the sum over all particles of the integral of `|grad u|^2` (so `hbar^2/(2m) = 1`) and `u = 0` at the edge of the allowed set. A ground state is a density matrix on the lowest eigenspace. For such a state let `n(k)` be the mean number of particles in the plane wave of momentum `k` in `(2 pi/L) Z^3`; so the `n(k)` add up to `N`, and `1 - n(0)/N` is the fraction outside the constant wave.

**Theorem.** Let `N` and `L` tend to infinity with `N/L^3` tending to a fixed `rho > 0`, and after that let `rho` tend to 0. Then for every bounded continuous function `f` on `R^3`

    (1/(N sqrt(rho a^3))) sum over k != 0 of f(k/sqrt(8 pi rho a)) n(k)   tends to   (8 pi)^(3/2)/(2 pi)^3  integral of f(t) g(t) dt,

    g(t) = (|t|^2 + 1)/(2 sqrt(|t|^4 + 2 |t|^2)) - 1/2,

uniformly over all ground states.

**Corollary.** In the same limits, uniformly over all ground states, `1 - n(0)/N = (8/(3 sqrt(pi))) sqrt(rho a^3) + o(sqrt(rho a^3))`.

**Soft potentials.** [*Quantum Depletion for Fixed Bounded Repulsive Potentials*](https://github.com/openai/math/tree/main/preprints/Quantum-Depletion-for-Fixed-Bounded-Repulsive-Potentials-October-5-2026), 5 October 2026: the corollary holds with `a` the scattering length of `v` for every fixed pair potential `v >= 0` that is bounded, measurable, radial, of compact support and not zero almost everywhere.

**What it does not say.** The theorem bounds the limit superior, for fixed small `rho`, of the distance to the right side; it does not claim that a limit exists for fixed `rho`. No rate is given for the error term, and nothing is claimed for positive temperature.

Source: OpenAI, *Quantum Depletion and Momentum Distribution in the Dilute Hard-Sphere Bose Gas*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Quantum-Depletion-and-Momentum-Distribution-in-the-Dilute-Hard-Sphere-Bose-Gas-October-5-2026
