---
rg: 2
id: small-ricci-energy-forces-standard-four-manifold-citation
kind: route
title: "Citation of OpenAI, An L^2 Einstein Gap for Nonnegatively Curved Four-Manifolds, main theorem of the introduction"
target: small-ricci-energy-forces-standard-four-manifold
requires:
  - einstein-four-manifolds-nonnegative-curvature
---

**By citation.** OpenAI, [*An L^2 Einstein Gap for Nonnegatively Curved Four-Manifolds*](https://github.com/openai/math/tree/main/preprints/An-L2-Einstein-Gap-for-Nonnegatively-Curved-Four-Manifolds-October-5-2026), 5 October 2026, main theorem of the introduction.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/An-L2-Einstein-Gap-for-Nonnegatively-Curved-Four-Manifolds-October-5-2026/einstein-gap.pdf

**Statement used.** The paper states the theorem under an explicit assumption, the classification of Einstein metrics with nonnegative sectional curvature. That classification is the corollary of the companion paper, which our page `einstein-four-manifolds-nonnegative-curvature` imports; this is why the route requires it.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this work. The Lean files of this family (their page `lean/docs/348.md`) do not cover this theorem.

**What we checked.** The statement and the introduction, in the LaTeX source. The proof was not read here.

**Credit, as the paper gives it.** The proof uses Hamilton's Ricci flow, Perelman's entropy, the almost-Schur inequality of De Lellis--Topping, and smoothing results in the line of Chan--Chen--Lee.
