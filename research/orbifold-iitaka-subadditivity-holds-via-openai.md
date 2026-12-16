---
rg: 2
id: orbifold-iitaka-subadditivity-holds-via-openai
kind: route
title: "OpenAI: orbifold and logarithmic Iitaka subadditivity, and additivity for smooth families of pairs"
target: orbifold-iitaka-subadditivity-holds
requires: []
---
**By citation.** OpenAI, [*Orbifold and logarithmic Iitaka subadditivity*](https://github.com/openai/math/tree/main/preprints/Orbifold-and-logarithmic-Iitaka-subadditivity-September-26-2026), 26 September 2026, Theorem 1.1 (Orbifold subadditivity) and the paragraphs after it. Part 3 is Corollary 1.2 of
OpenAI, [*The reverse logarithmic Kodaira inequality and additivity*](https://github.com/openai/math/tree/main/preprints/The-reverse-logarithmic-Kodaira-inequality-and-additivity-September-26-2026), 26 September 2026,
where Theorem 1.1 is the inequality from above and the other one comes from the first paper.

- First paper: "This is a positive resolution of Campana's orbifold Iitaka conjecture in its rational SNC, Fujiki-class-C formulation, including coefficient one".
- Second paper: "This gives a positive resolution of Popa's logarithmic additivity conjecture in its projective reduced-SNC, stratum-smooth formulation".

**Status.** Preprint, written by an internal model of OpenAI. OpenAI lists a Lean proof
([scope page](https://github.com/openai/math/blob/main/lean/docs/033.md)): only a part of the second paper: if the very general fibre has logarithmic Kodaira dimension `-oo`, so has the total space. Subadditivity and the other cases of equality are outside it. We did not run it.

**What we checked.** The statements, in the two papers themselves (PDFs at commit `d8a83e9` of openai/math, read on
2026-12-16). The proof was not read here.
