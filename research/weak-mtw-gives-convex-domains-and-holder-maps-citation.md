---
rg: 2
id: weak-mtw-gives-convex-domains-and-holder-maps-citation
kind: route
title: "Citation of OpenAI, Global Support and Convex Injectivity Domains under Weak MTW, first theorem of the introduction (convexity)"
target: weak-mtw-gives-convex-domains-and-holder-maps
requires: []
---

**By citation.** OpenAI, [*Global Support and Convex Injectivity Domains under Weak MTW*](https://github.com/openai/math/tree/main/preprints/Global-Support-and-Convex-Injectivity-Domains-under-Weak-MTW-September-25-2026), 25 September 2026, first theorem of the introduction (convexity).
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Global-Support-and-Convex-Injectivity-Domains-under-Weak-MTW-September-25-2026/paper.pdf

Also: OpenAI, [*Uniform Bi-Hölder Transport from Weak MTW*](https://github.com/openai/math/tree/main/preprints/Uniform-Bi-Holder-Transport-from-Weak-MTW-September-25-2026), 25 September 2026, main theorem of the introduction.
PDF at the same commit: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Uniform-Bi-Holder-Transport-from-Weak-MTW-September-25-2026/paper.pdf

**Statement used.** The target is the theorem on convexity of the first paper and the main theorem of the second. The second paper uses the first one as an input.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this work. The repository has a Lean page for these two papers (`lean/docs/360.md`). By its own account the formalized results cover both theorems on the target. We did not run it.

**What we checked.** The statements and the introductions, in the LaTeX source. The proofs were not read here. The Lean page was read, the Lean code was not.

**Credit, as the papers give it.** The condition is due to Ma, Trudinger and Wang (2005), in the weak form to Trudinger and Wang (2009). Villani (2011) proposed that it should force convexity of all injectivity domains. Loeper and Villani (2010) had results under the strong condition for nonfocal manifolds, and Figalli, Gallouët and Rifford (2015) proved the convexity under the weak condition for nonfocal manifolds. Figalli, Rifford and Villani (2011) proved that continuity of the optimal maps for all such densities implies the weak condition and convex injectivity domains, and the converse on surfaces. Hölder estimates for smooth costs are due to Figalli, Kim and McCann (2013).
