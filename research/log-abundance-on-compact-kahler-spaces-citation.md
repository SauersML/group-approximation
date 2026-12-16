---
rg: 2
id: log-abundance-on-compact-kahler-spaces-citation
kind: route
title: "Citation of OpenAI, Log abundance for compact Kähler spaces under logarithmic Iitaka subadditivity, the main theorem"
target: log-abundance-on-compact-kahler-spaces
requires:
  - orbifold-iitaka-subadditivity-holds
---

**By citation.** OpenAI, [*Log abundance for compact Kähler spaces under logarithmic Iitaka subadditivity*](https://github.com/openai/math/tree/main/preprints/Log-abundance-for-compact-Kahler-spaces-under-logarithmic-Iitaka-subadditivity-October-6-2026), 6 October 2026, the main theorem (Theorem 1.2) and Theorem 2.13 (Good divisorial decomposition), with Definition 2.1.
PDF at the commit read here (`d8a83e95f278`, 15 December 2026): https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Log-abundance-for-compact-Kahler-spaces-under-logarithmic-Iitaka-subadditivity-October-6-2026/main.pdf

**Statement used.** The target is the main theorem and Theorem 2.13, with Assumption 1.1 of the paper replaced by the page in `requires`; this replacement is ours. The assumption is Corollary 6.2 of *Orbifold and logarithmic Iitaka subadditivity* (26 September 2026), with the same hypotheses on the map, the varieties, the boundaries and the fibre, and the same conventions: the Iitaka dimension is minus infinity if there are no sections, minus infinity plus anything is minus infinity, and a point has dimension zero.

**Status of the source (checked 2026-12-16).** Preprint, not refereed. The repository says that its manuscripts were produced by an unnamed internal OpenAI model; it names no human author for this one. The repository lists no Lean proof for it.

**What we checked.** The main theorem and the parts of the introduction on history, in the LaTeX source; Theorem 2.13, Definition 2.1 and Assumption 1.1, in the PDF; Corollary 6.2 and the conventions of the other paper, in its PDF. The proofs were not read here.

**Credit, as the paper gives it.** For projective threefolds abundance is due to Y. Miyaoka and Y. Kawamata, and log abundance to S. Keel, K. Matsuki and J. McKernan. For compact Kähler threefolds F. Campana, A. Hoering and T. Peternell treated the case without boundary, and O. Das and W. Ou (2026) log canonical pairs. The proof uses a cone theorem and related results of C. Hacon and L. Xie (2026) and results of several other papers of OpenAI, among them *Log abundance in characteristic zero* (24 September 2026) for the projective case.
