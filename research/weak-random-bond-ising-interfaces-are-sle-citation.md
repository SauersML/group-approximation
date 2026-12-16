---
rg: 2
id: weak-random-bond-ising-interfaces-are-sle-citation
kind: route
title: "Citation of OpenAI, Quenched SLE3 limits for general weak random-bond Ising models, the main theorem"
target: weak-random-bond-ising-interfaces-are-sle
requires: []
---

**By citation.** OpenAI, [*Quenched SLE3 limits for general weak random-bond Ising models*](https://github.com/openai/math/tree/main/preprints/Quenched-SLE3-limits-for-general-weak-random-bond-Ising-models-October-5-2026), 5 October 2026, the main theorem.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Quenched-SLE3-limits-for-general-weak-random-bond-Ising-models-October-5-2026/general-weak-random-bond-ising.pdf

**Statement used.** The main theorem of the first paper; the main theorems of the two others are linked on the claim page.

**Status of the source (checked 2026-12-16).** Three preprints, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for any of them. The Lean proof of the family of the first two papers (`lean/docs/218.md`) covers another result: a comparison of conditional Ising probabilities on finite graphs with pinned spins. The limits of this page are not covered, and the repository lists no Lean proof for the family of the third paper.

**What we checked.** The theorems and the parts of the introductions on history, in the LaTeX source. The proofs were not read here.

**Credit, as the paper gives it.** Without disorder both limits are due to D. Chelkak, H. Duminil-Copin, C. Hongler, A. Kemppainen and S. Smirnov. A. B. Harris's criterion (1974) leaves the case of the planar Ising model open; Vik. S. and Vl. S. Dotsenko, B. N. Shalaev, R. Shankar and A. W. W. Ludwig studied it by calculations of theoretical physics. R. Mahfouf (2025) proved convergence of the random-cluster interface when the disorder tends to 0 with the mesh. The general theorem builds on the paper on two values and on OpenAI's *SLE3 universality for weak finite-range Ising interactions* (23 September 2026); the paper on the random-cluster model builds on the paper on two values and on OpenAI's *Conformal Limits of Critical Square-Lattice Random-Cluster Interfaces* (5 October 2026).
