---
rg: 2
id: uniform-index-for-slc-log-calabi-yau-pairs-citation
kind: route
title: "Citation of OpenAI, Uniform indices for semi-log-canonical log Calabi-Yau pairs, the main theorem"
target: uniform-index-for-slc-log-calabi-yau-pairs
requires: []
---

**By citation.** OpenAI, [*Uniform indices for semi-log-canonical log Calabi-Yau pairs*](https://github.com/openai/math/tree/main/preprints/Uniform-indices-for-semi-log-canonical-log-Calabi-Yau-pairs-October-5-2026), 5 October 2026, the main theorem.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Uniform-indices-for-semi-log-canonical-log-Calabi-Yau-pairs-October-5-2026/uniform-slc-index.pdf

**Statement used.** The main theorem is the target.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this one. The repository lists no Lean proof for it.

**What we checked.** The theorem and the parts of the introduction on history and consequences, in the LaTeX source. The proof was not read here.

**Credit, as the paper gives it.** The conjecture is stated in a paper of C. Jiang and H. Liu (2021), who proved it in dimension at most three. That each pair has some such multiple when `K_X + B` is only numerically trivial is due to Y. Gongyo. Y. Xu reduced the semi-log-canonical case to normal pairs and a bound for representations, and C. Birkar treated rationally connected klt pairs. The proof uses several other papers of OpenAI. Two are its main inputs: the index theorem for normal pairs (*Uniform Pluricanonical Iitaka Fibrations*) and good minimal models (*Log abundance in characteristic zero*, the source of `log-abundance-holds-in-characteristic-zero`). A product decomposition and some constructions come from two more.
