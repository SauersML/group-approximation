---
rg: 2
id: weakly-reversible-mass-action-is-permanent-citation
kind: route
title: "Citation of OpenAI, Uniform Permanence in Weakly Reversible Mass-Action Systems, the main theorem"
target: weakly-reversible-mass-action-is-permanent
requires: []
---

**By citation.** OpenAI, [*Uniform Permanence in Weakly Reversible Mass-Action Systems*](https://github.com/openai/math/tree/main/preprints/Uniform-Permanence-in-Weakly-Reversible-Mass-Action-Systems-October-5-2026), 5 October 2026, the main theorem.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Uniform-Permanence-in-Weakly-Reversible-Mass-Action-Systems-October-5-2026/permanence.pdf

**Statement used.** The main theorem is the target.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this one. A Lean proof in the repository (`lean/docs/149.md`) covers a weaker statement, the theorem of an earlier paper of OpenAI (*Boundedness and persistence of weakly reversible mass-action systems*, 25 September 2026) on which this one builds: every solution with positive start exists for all positive times and stays between two positive bounds, which may depend on the start. One set `K` for all starting points is not covered. We did not run it.

**What we checked.** The theorem and the parts of the introduction on history and consequences, in the LaTeX source. The proof was not read here.

**Credit, as the paper gives it.** The question goes back to M. Feinberg (1987). Permanence was known for two species (G. Craciun, F. Nazarov and C. Pantea) and for networks in one connected piece (M. Gopalkrishnan, E. Miller and A. Shiu; second proof by B. Boros and J. Hofbauer). Craciun has a manuscript of 23 September 2026 that proves persistence for bounded solutions, also if the rates vary in time between positive bounds.
