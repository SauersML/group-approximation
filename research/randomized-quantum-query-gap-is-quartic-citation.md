---
rg: 2
id: randomized-quantum-query-gap-is-quartic-citation
kind: route
title: "Citation of OpenAI, A Nearly Quartic Separation Between Randomized and Quantum Query Complexity, the main theorem"
target: randomized-quantum-query-gap-is-quartic
requires: []
---

**By citation.** OpenAI, [*A Nearly Quartic Separation Between Randomized and Quantum Query Complexity*](https://github.com/openai/math/tree/main/preprints/A-Nearly-Quartic-Separation-Between-Randomized-and-Quantum-Query-Complexity-October-5-2026), 5 October 2026, the main theorem.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-Nearly-Quartic-Separation-Between-Randomized-and-Quantum-Query-Complexity-October-5-2026/quartic-query-separation.pdf

**Statement used.** The main theorem is the target.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this one. The repository lists no Lean proof for it.

**What we checked.** The theorem and the parts of the introduction on history and consequences, in the LaTeX source. The proof was not read here.

**Credit, as the paper gives it.** The upper bound is not new: Aaronson, Ben-David, Kothari, Rao and Tal (2021) proved it even for deterministic queries, using H. Huang's theorem on sensitivity, and they conjectured the exponent 3 for randomized ones. The best separation before was the power `3 - o(1)` (Bansal and Sinha; Sherstov, Storozhenko and Wu).
