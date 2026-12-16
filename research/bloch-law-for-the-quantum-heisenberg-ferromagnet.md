---
rg: 2
id: bloch-law-for-the-quantum-heisenberg-ferromagnet
kind: claim
title: "As T -> 0 the spontaneous magnetization of a three-dimensional quantum Heisenberg ferromagnet with finite-range couplings J >= 0 falls below its maximum by Bloch's T^(3/2) term to leading order (OpenAI)"
---

**ESTABLISHED (literature import)** by `bloch-law-for-the-quantum-heisenberg-ferromagnet-citation`. The result is OpenAI's, not ours.

Let `S` be one of `1/2, 1, 3/2, ...`, and let `J >= 0` be a function on `Z^3` with finite support, `J(0) = 0`, `J(z) = J(-z)`, whose support generates `Z^3`. On the box `B_N = {-N, ..., N}^3` with free boundary let `H` be minus one half of the sum of `J(y-x) S_x . S_y` over all ordered pairs, for spins of size `S`, and `M` the sum of the third spin components. Put

    p(h) = lim over N of  (1/(beta |B_N|)) log Tr exp(-beta (H - h M)),        m(beta) = the right derivative of p at h = 0,

the spontaneous magnetization at temperature `1/beta`. Let `D` be the matrix `(S/2)` times the sum of `J(z) z z^T` over all `z`.

**Theorem.** As `beta` tends to infinity, `beta^(3/2) (S - m(beta))` tends to `zeta(3/2) / (8 pi^(3/2) sqrt(det D))`.

**The next term,** for `J = 1` between nearest neighbours and 0 otherwise: [*The first lattice correction to Bloch's law*](https://github.com/openai/math/tree/main/preprints/The-first-lattice-correction-to-Blochs-law-October-5-2026), 5 October 2026. With `s = beta S`,

    S - m(beta)  =  zeta(3/2)/(8 pi^(3/2)) s^(-3/2)  +  3 zeta(5/2)/(128 pi^(3/2)) s^(-5/2)  +  o(s^(-5/2)).

**What it does not say.** The order of the limits is part of the theorem: first the volume, then the field `h`, then the temperature. The interaction has finite range and no negative values.

Source: OpenAI, *Bloch's Law for Finite-Range Heisenberg Ferromagnets in Three Dimensions*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Blochs-Law-for-Finite-Range-Heisenberg-Ferromagnets-in-Three-Dimensions-October-5-2026
