---
rg: 2
id: klt-complements-of-fano-contractions-are-bounded-citation
kind: route
title: "Citation of OpenAI, Bounded klt complements for Fano contractions, theorem and corollary of the introduction"
target: klt-complements-of-fano-contractions-are-bounded
requires: []
---

**By citation.** OpenAI, [*Bounded klt complements for Fano contractions*](https://github.com/openai/math/tree/main/preprints/Bounded-klt-complements-for-Fano-contractions-September-25-2026), 25 September 2026, theorem and corollary of the introduction.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Bounded-klt-complements-for-Fano-contractions-September-25-2026/Bounded-klt-complements-for-Fano-contractions-September-25-2026.pdf

Also: OpenAI, [*Uniform Cartier sections for Fano type contractions*](https://github.com/openai/math/tree/main/preprints/Uniform-Cartier-sections-for-Fano-type-contractions-September-25-2026), 25 September 2026, first theorem of the introduction.
PDF at the same commit: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Uniform-Cartier-sections-for-Fano-type-contractions-September-25-2026/Uniform-Cartier-sections-for-Fano-type-contractions-September-25-2026.pdf

**Statement used.** The target is the theorem and the corollary of the first paper and the first theorem of the second. All three theorems use an equivalence proved by Chen for complex varieties; the first and the third are then carried over to every algebraically closed field of characteristic zero.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this work. The repository has a Lean page for this group of papers (`lean/docs/066.md`). By its own account it covers one compactness result used on the way in the second paper; the theorems on the target are not formalized. We did not run it.

**What we checked.** The statements and the introductions, in the LaTeX source. The proofs were not read here. The Lean page was read, the Lean code was not.

**Credit, as the papers give it.** Complements are due to Shokurov (1993, 2000), who conjectured their boundedness. Birkar (2019) proved it for log canonical complements of Fano type fibrations with hyperstandard coefficients, and later (arXiv:2305.18770) for klt complements of Fano fibrations over curves without boundary. Chen (arXiv:2403.01154) proved that bounded klt complements, the statement on Cartier divisors and its case `X = Z` are equivalent over the complex numbers, and proved all three for bases of dimension at most two.
