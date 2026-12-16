---
rg: 2
id: laughlin-gap-is-stable-under-weak-potentials
kind: claim
title: "The spectral gap above the Laughlin state at filling 1/3 on the sphere survives all weak bounded scalar potentials projected to the lowest Landau level, with one threshold and one lower bound for all large particle numbers (OpenAI)"
distinct_from:
  laughlin-state-has-a-spectral-gap: "That page is about the gap without potential. This one says that the gap stays when a weak potential is added."
---

**ESTABLISHED (literature import)** by `laughlin-gap-is-stable-under-weak-potentials-citation`. The result is OpenAI's, not ours.

**The model.** For `N >= 2` let `q = 3(N - 1)`, let `S_q` be the round sphere of radius `sqrt(q/2)`, and let `U_q` be the lowest Landau level on it with `q` flux quanta, which is the irreducible representation of `SU(2)` of spin `q/2`. On the space of antisymmetric `N`-particle vectors over `U_q` let

    H = sum over i < j of P_ij,

where `P_ij` is the projection of the pair `i, j` onto total spin `q - 1`. The Laughlin vector, the product over `i < j` of `(z_i0 z_j1 - z_i1 z_j0)^3`, has energy 0. For a bounded real function `f` on `S_q` let `V(f)` be the sum over all particles of the operator "multiply by `f` and project back to `U_q`".

**Theorem.** There are constants `l > 0`, `D > 0` and `N_0` such that for every `N >= N_0`, every real measurable `f` on `S_(3(N-1))` with `|f| <= 1`, and every real `s` with `|s| <= l`, the two lowest eigenvalues `E_0 <= E_1` of `H + s V(f)`, counted with multiplicity, satisfy

    E_1 - E_0 >= D.

In particular the ground state is unique.

**What it does not say.** The theorem gives no values for the constants. The perturbation is a sum of one-particle potentials; changes of the pair interaction are not treated.

Source: OpenAI, *Uniform Stability of the Spherical Laughlin Gap*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Uniform-Stability-of-the-Spherical-Laughlin-Gap-October-5-2026
