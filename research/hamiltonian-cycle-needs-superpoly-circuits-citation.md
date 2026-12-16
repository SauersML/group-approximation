---
rg: 2
id: hamiltonian-cycle-needs-superpoly-circuits-citation
kind: route
title: "Citation of OpenAI, Circuit lower bounds for Hamiltonian cycle and the permanent, the theorem on unrestricted arithmetic circuits"
target: hamiltonian-cycle-needs-superpoly-circuits
requires: []
---

**By citation.** OpenAI, [*Circuit lower bounds for Hamiltonian cycle and the permanent*](https://github.com/openai/math/tree/main/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026), 24 November 2026, the theorem on unrestricted arithmetic circuits.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/paper.pdf

**Statement used.** The theorem is the target.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this one. A Lean proof is linked (`lean/docs/379.md`). It covers a weaker bound: for every `C` and every characteristic `q` there is a threshold beyond which exact circuits for the Hamiltonian cycle polynomial of order `N` over every field of characteristic `q` need more than `N^C` gates, and the same for the permanent if `q` is not 2. The bound of this page is not formalized.

**What we checked.** The theorem and the parts of the introduction on history, in the LaTeX source. The proof was not read here.
