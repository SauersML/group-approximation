---
rg: 2
id: fk-ising-map-spectra-converge-to-liouville-citation
kind: route
title: "Citation of OpenAI, Spectral convergence for critical FK-Ising planar maps, the theorem on the joint spectral limit"
target: fk-ising-map-spectra-converge-to-liouville
requires: []
---

**By citation.** OpenAI, [*Spectral convergence for critical FK-Ising planar maps*](https://github.com/openai/math/tree/main/preprints/Spectral-convergence-for-critical-FK-Ising-planar-maps-October-5-2026), 5 October 2026, the theorem on the joint spectral limit.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Spectral-convergence-for-critical-FK-Ising-planar-maps-October-5-2026/spectral-convergence-critical-fk-ising-planar-maps.pdf

**Statement used.** The theorem on the joint spectral limit in the first paper; the main theorems of the two others are linked on the claim page.

**Status of the source (checked 2026-12-16).** Three preprints, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for any of them. The Lean proof of this family (`lean/docs/211.md`) covers another theorem: for fixed `q > 4` critical random-cluster maps converge to the Brownian continuum random tree. The theorems of this page are not covered.

**What we checked.** The theorems and the parts of the introductions on history, in the LaTeX source. The proofs were not read here.

**Credit, as the paper gives it.** S. Sheffield (2016) encoded such maps by words; E. Gwynne, C. Mao and X. Sun and then Gwynne and Sun studied their scaling limits. B. Duplantier, J. Miller and Sheffield developed the theory of matings of trees. Liouville Brownian motion was constructed by C. Garban, R. Rhodes and V. Vargas and by N. Berestycki. Berestycki and Gwynne (2022) proved convergence of walks to it for mated-CRT maps, with a time scale whose constant they left open. The first and the third paper use OpenAI's *Canonical conformal limits of subcritical FK planar maps* and *Metric-measure limits of subcritical FK and spanning-tree planar maps* (24 September 2026); the second uses the first.
