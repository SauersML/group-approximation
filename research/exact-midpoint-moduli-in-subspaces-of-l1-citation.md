---
rg: 2
id: exact-midpoint-moduli-in-subspaces-of-l1-citation
kind: route
title: "Citation of OpenAI, Exact asymptotic moduli in a Daugavet subspace of L1, the main theorem"
target: exact-midpoint-moduli-in-subspaces-of-l1
requires: []
---

**By citation.** OpenAI, [*Exact asymptotic moduli in a Daugavet subspace of L1*](https://github.com/openai/math/tree/main/preprints/Exact-asymptotic-moduli-in-a-Daugavet-subspace-of-L1-September-27-2026), 27 September 2026, the main theorem.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Exact-asymptotic-moduli-in-a-Daugavet-subspace-of-L1-September-27-2026/manuscript.pdf

**Statement used.** The main theorem is the target.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this one. A Lean proof is linked (`lean/docs/331.md`). It covers both formulas, at every unit vector and for the infima, and that no equivalent norm is AUC. It also constructs a subspace of `L^1` with the two properties.

**What we checked.** The theorem and the parts of the introduction on history, in the LaTeX source. The proof was not read here.

**Credit, as the paper gives it.** S. Dilworth, D. Kutzarova, N. L. Randrianarivony, J. Revalski and N. Zhivkov (2016) introduced the midpoint condition, that the infimum of `H(x, t)` over `x` is positive for every `t > 0`, and asked whether it gives an equivalent AUC norm. F. Baudier (2026) answered no: he proved the condition for subspaces of `L^1` whose unit ball is relatively compact in measure and applied this to an example of V. Kadets and D. Werner with the Daugavet property. The paper refines this to the exact values at every unit vector, and constructs such a space after Kadets and Werner.
