---
rg: 2
id: bose-condensation-for-dilute-hard-spheres-citation
kind: route
title: "Citation of OpenAI, Bose-Einstein condensation at positive temperature in the dilute hard-sphere gas, the main theorem"
target: bose-condensation-for-dilute-hard-spheres
requires: []
---

**By citation.** OpenAI, [*Bose-Einstein condensation at positive temperature in the dilute hard-sphere gas*](https://github.com/openai/math/tree/main/preprints/Bose-Einstein-condensation-at-positive-temperature-in-the-dilute-hard-sphere-gas-October-5-2026), 5 October 2026, the main theorem.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Bose-Einstein-condensation-at-positive-temperature-in-the-dilute-hard-sphere-gas-October-5-2026/positive-temperature-hard-spheres.pdf

**Statement used.** The main theorem is the target.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this one. The Lean proof of this family (`lean/docs/267.md`) covers the condensate in the ground state, that is, at temperature zero. Positive temperature is not covered.

**What we checked.** The theorem and the parts of the introduction on history and consequences, in the LaTeX source. The proof was not read here.

**Credit, as the paper gives it.** This definition of the condensate is due to O. Penrose and L. Onsager. For limits in which the scattering length or the density goes to zero as the number of particles grows, condensation was known in several cases: E. Lieb and R. Seiringer for the ground state, A. Deuchert, Seiringer and J. Yngvason at positive temperature. M. Aizenman, Lieb, Seiringer, J. P. Solovej and Yngvason had it for a lattice gas with half of the places filled. A. Suto (2023) has a theorem in the continuum at fixed parameters for interactions whose Fourier transform is also nonnegative, which excludes hard spheres. The proof builds on two other papers of OpenAI, one on the ground state of hard spheres and one on bounded repulsive interactions of finite range at positive temperature; they were not read here.
