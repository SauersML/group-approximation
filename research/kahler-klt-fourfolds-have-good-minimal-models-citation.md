---
rg: 2
id: kahler-klt-fourfolds-have-good-minimal-models-citation
kind: route
title: "Citation of OpenAI, Conditional good minimal models for compact Kähler fourfolds, main theorem and the theorem on nonvanishing in the introduction"
target: kahler-klt-fourfolds-have-good-minimal-models
requires:
  - kahler-fourfold-abundance-after-nonvanishing
  - kahler-fourfold-minimal-model-programs-terminate
  - orbifold-iitaka-subadditivity-holds
---

**By citation.** OpenAI, [*Conditional good minimal models for compact Kähler fourfolds*](https://github.com/openai/math/tree/main/preprints/Conditional-good-minimal-models-for-compact-Kahler-fourfolds-October-6-2026), 6 October 2026, main theorem and the theorem on nonvanishing in the introduction.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Conditional-good-minimal-models-for-compact-Kahler-fourfolds-October-6-2026/paper.pdf

**Statement used.** The target is the main theorem and the theorem on nonvanishing, with the three assumptions of the paper replaced by the pages in `requires`; this replacement is ours. The assumption on abundance is Theorem 1.1 of the paper behind `kahler-fourfold-abundance-after-nonvanishing`. The assumption on subadditivity is Theorem 1.1 of *Orbifold and logarithmic Iitaka subadditivity* (26 September 2026), together with a formula for the orbifold base on neat models, which that paper quotes from Campana (2004). The assumption on the program is Theorem 6.24, with Lemma 3.2 and Propositions 3.4 and 6.23, of *Finite ordinary minimal model programs on compact Kähler fourfolds* (6 October 2026). These say more than our page: every negative extremal ray has a step, and the contraction and the flip are described.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this work. The repository lists no Lean proof for it.

**What we checked.** The introduction and the section with the three assumptions, in the LaTeX source, compared with the statements in the three papers that supply them. The proofs were not read here. This is the edition of 6 October 2026; the one of 5 October 2026 is not used.

**Credit, as the paper gives it.** The paper names Birkar, Cascini, Hacon and McKernan (2010) for the projective program, and for compact Kähler threefolds the work of Demailly and Peternell (2003), of Höring and Peternell (2016), of Campana, Höring and Peternell (2016) and of Guenancia and Păun (2025). Work on fourfolds and on pseudo-effective adjoints that it names is by Das, Hacon and Păun (2024) and by Höring, Lazić and Lehn (2025).
