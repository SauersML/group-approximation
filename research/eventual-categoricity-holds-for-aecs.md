---
rg: 2
id: eventual-categoricity-holds-for-aecs
kind: claim
title: "If an abstract elementary class has exactly one model of some large enough size, then it has exactly one model of each larger size (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Eventual categoricity for abstract elementary classes*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Eventual-Categoricity-for-Abstract-Elementary-Classes-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.2.

**Statement.** For every infinite cardinal `λ` there is a cardinal `μ >= λ` such that the following holds for every abstract elementary class `K` with Löwenheim--Skolem number at most `λ`. If for some `κ >= μ` the class has exactly one model of size `κ` up to isomorphism, then it has exactly one for every
`κ' >= μ`. This is proved in ZFC, without amalgamation, tameness or large cardinals.

**The question it answers.** Shelah's eventual categoricity conjecture, the extension of Morley's theorem from first-order theories to abstract elementary classes. Published theorems needed further axioms of set theory or conditions on the class (Makkai and Shelah; Grossberg and VanDieren; Boney; Vasey; Shelah and Vasey). The paper
also reports that Espíndola announced eventual categoricity for arbitrary classes, and later a theorem with an explicit threshold; it calls these separate public claims and uses nothing from them.

**What it gives us.** It applies to a class of groups or rings with a relation "good subgroup" or "good subring" whenever the axioms of Definition 1.1 of the paper hold, even if no first-order axioms describe the class. Besides invariance under isomorphism these are: (a) a good subobject of a good subobject is good, and a good subobject of `N` that lies in a good subobject `M` of `N` is
good in `M`; (b) the union of a chain of good subobjects is in the class, each member is good in the union, and if all members are good in `N`, so is the union; (c) each subset lies in a good subobject of about the same size. For such a class uniqueness at one large size
gives uniqueness at all larger sizes. It says nothing about countable groups.

**What it leaves open.** An explicit value of `μ`. Under the continuum hypothesis one proposed value is too small: OpenAI, [*A CH Obstruction to a Prescribed Categoricity Threshold*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-CH-Obstruction-to-a-Prescribed-Categoricity-Threshold-September-24-2026/paper.pdf), 24 September 2026 (as cited in the introduction).
