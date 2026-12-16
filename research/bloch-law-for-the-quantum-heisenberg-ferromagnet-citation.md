---
rg: 2
id: bloch-law-for-the-quantum-heisenberg-ferromagnet-citation
kind: route
title: "Citation of OpenAI, Bloch's Law for Finite-Range Heisenberg Ferromagnets in Three Dimensions, the main theorem"
target: bloch-law-for-the-quantum-heisenberg-ferromagnet
requires: []
---

**By citation.** OpenAI, [*Bloch's Law for Finite-Range Heisenberg Ferromagnets in Three Dimensions*](https://github.com/openai/math/tree/main/preprints/Blochs-Law-for-Finite-Range-Heisenberg-Ferromagnets-in-Three-Dimensions-October-5-2026), 5 October 2026, the main theorem.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Blochs-Law-for-Finite-Range-Heisenberg-Ferromagnets-in-Three-Dimensions-October-5-2026/bloch-law-heisenberg.pdf

**Statement used.** The main theorem of the first paper; the corollary of the introduction of the second, which is linked on the claim page.

**Status of the source (checked 2026-12-16).** Two preprints, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for any of them. The Lean proof of this family (`lean/docs/271.md`) covers a weaker statement for nearest neighbours, in every dimension from 3 on: at low temperature there is an equilibrium state with magnetization at least `S/4`. The asymptotic formulas are not covered.

**What we checked.** The theorems and the parts of the introductions on history and consequences, in the LaTeX source. The proofs were not read here.

**Credit, as the paper gives it.** F. Bloch derived the law in 1930 from spin waves, without a proof in the mathematical sense. F. J. Dyson (1956) developed the expansion and has the `T^(5/2)` term in it; his treatment of the remaining terms was not a proof. For the free energy M. Correggi, A. Giuliani and R. Seiringer proved the corresponding leading term (2015). N. D. Mermin and H. Wagner showed that in dimensions one and two there is no spontaneous magnetization at positive temperature.
