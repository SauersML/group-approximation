---
rg: 2
id: free-ising-on-trees-factor-of-iid-threshold-citation
kind: route
title: "Citation of OpenAI, The sharp factor-of-IID threshold for the free Ising model on regular trees, Theorem 1.1"
target: free-ising-on-trees-factor-of-iid-threshold
requires: []
---

**By citation.** OpenAI, [*The sharp factor-of-IID threshold for the free Ising model on regular trees*](https://github.com/openai/math/tree/main/preprints/The-sharp-factor-of-IID-threshold-for-the-free-Ising-model-on-regular-trees-September-26-2026), 26 September 2026, Theorem 1.1.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-sharp-factor-of-IID-threshold-for-the-free-Ising-model-on-regular-trees-September-26-2026/article.pdf

**Statement used.** Theorem 1.1 is the target.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this one. A Lean proof is in the repository and covers the "if and only if", with equality, for maps that commute with each automorphism almost surely (`lean/docs/236.md`). The last sentence of the theorem (every automorphism at every input) is not covered. We did not run it.

**What we checked.** The statement and the introduction, in the LaTeX source. The proof was not read here.

**Credit, as the paper gives it.** The direction "above the threshold it is not a factor" was known (A. Sly, in R. Lyons, *Factors of IID on trees*). New is the construction in the whole range, conjectured by D. Nam, A. Sly and L. Zhang.
