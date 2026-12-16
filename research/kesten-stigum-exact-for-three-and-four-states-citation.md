---
rg: 2
id: kesten-stigum-exact-for-three-and-four-states-citation
kind: route
title: "Citation of OpenAI, The Reconstruction Threshold for the Ferromagnetic Four-State Potts Model, the main theorem and the paragraph after it"
target: kesten-stigum-exact-for-three-and-four-states
requires: []
---

**By citation.** OpenAI, [*The Reconstruction Threshold for the Ferromagnetic Four-State Potts Model*](https://github.com/openai/math/tree/main/preprints/The-Reconstruction-Threshold-for-the-Ferromagnetic-Four-State-Potts-Model-October-5-2026), 5 October 2026, the main theorem and the paragraph after it.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Reconstruction-Threshold-for-the-Ferromagnetic-Four-State-Potts-Model-October-5-2026/four-state-potts.pdf

**Statement used.** The main theorems of both papers.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this one. The Lean file of this family (`lean/docs/229.md`) covers only the known direction for three states: reconstruction if `d L^2 > 1`. The new direction is not covered. Both proofs are computer assisted: for four states programs with exact arithmetic check polynomial inequalities, and for three states programs are used in the argument for negative `L`. We did not run them.

**What we checked.** The theorem and the parts of the introduction on history and consequences, in the LaTeX source. The proof was not read here.

**Credit, as the paper gives it.** That `d L^2 > 1` is enough goes back to H. Kesten and B. Stigum (1966). M. Mezard and A. Montanari (2006) predicted that it is necessary for few states. A. Sly (2011) proved it for three states and large `d`, and showed that it fails for five or more; E. Mossel, Sly and Y. Sohn treated three and four states for large `d`, also on Poisson trees.
