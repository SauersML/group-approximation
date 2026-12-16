---
rg: 2
id: kahler-fourfold-minimal-model-programs-terminate-citation
kind: route
title: "Citation of OpenAI, Finite ordinary minimal model programs on compact Kähler fourfolds, main theorem of the introduction"
target: kahler-fourfold-minimal-model-programs-terminate
requires:
  - kahler-fourfold-flips-terminate
---

**By citation.** OpenAI, [*Finite ordinary minimal model programs on compact Kähler fourfolds*](https://github.com/openai/math/tree/main/preprints/Finite-ordinary-minimal-model-programs-on-compact-Kahler-fourfolds-October-6-2026), 6 October 2026, main theorem of the introduction.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Finite-ordinary-minimal-model-programs-on-compact-Kahler-fourfolds-October-6-2026/paper.pdf

**Statement used.** The target is the main theorem. The paper takes the termination of given flips from the paper behind `kahler-fourfold-flips-terminate`. That paper in turn uses parts of this one, on relative programs, extraction and special termination; this paper says that these parts are independent of the termination theorem.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this work. The repository lists no Lean proof for it.

**What we checked.** The statement and the introduction, in the LaTeX source, in the latest edition. The proof was not read here.

**Credit, as the paper gives it.** Höring and Peternell (2016) constructed minimal models for compact Kähler threefolds that are not uniruled. For fourfolds Das, Hacon and Păun (2024) proved the klt case when the adjoint divisor is Q-linearly equivalent to an effective one. The relative program is that of Fujino (2022), the cone theorem that of Hacon and Xie (2026). Methods for termination come from Shokurov, from Kawamata, Matsuda and Matsuki, from Fujino, and from Alexeev, Hacon and Kawamata.
