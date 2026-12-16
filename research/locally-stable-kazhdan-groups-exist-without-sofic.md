---
rg: 2
id: locally-stable-kazhdan-groups-exist-without-sofic
kind: claim
title: The unit group of the binary Leavitt algebra is finitely presented, has property (T) and is stable in permutations and in the Hilbert-Schmidt norm
distinct_from:
  binary-leavitt-unit-group-is-permutation-stable: that is stability in permutations for the same group; this adds property (T), finite presentation and Hilbert-Schmidt stability, and compares with the printed question.
  infinite-simple-group-permutation-stable-iff-nonsofic: that is the permutation dichotomy for simple groups; this uses it and proves the Hilbert-Schmidt version of one direction.
---
**Statement.** Let `H` be the unit group of the binary Leavitt algebra `L_(F_2)(1,2)`. Then `H` is infinite, finitely presented, simple and has property (T), and

1. `H` is stable in permutations, so it is locally stable in permutations in the sense of Bradford, and
2. `H` is Hilbert-Schmidt stable, so it is locally Hilbert-Schmidt stable.

In both cases every almost homomorphism is asymptotically trivial. In particular every homomorphism from `H` to a finite symmetric group or to a unitary group `U(k)` is trivial.

**The question.** H. Bradford, *Local permutation stability*, arXiv:2211.15249v2, p. 33, Question 6.7, attributed to A. Lubotzky: "Does there exist a finitely generated locally stable group with Kazhdan's Property (T)?" Finite groups are
a trivial example and surely not meant. For infinite groups, with no assumption of soficity, the answer is yes, for a degenerate reason (see Trust).

**What was known.** For sofic groups the answer is no: F. Fournier-Facio, M. Gerasimova and P. Spaas, arXiv:2307.13155, prove that an infinite sofic group with property (T) is not locally stable in permutations, and an infinite hyperlinear one is
not locally Hilbert-Schmidt stable. This extends O. Becker and A. Lubotzky, arXiv:1809.00632. F. Fournier-Facio, *Stability, approximable quotients, and higher property (T)*, arXiv:2512.09180, Proposition B and the paragraph after it, already
observed that if a nonsofic (nonhyperlinear) group exists, then the hypothesis "sofic" ("hyperlinear") is necessary in these theorems, also in the local versions, because a group without nontrivial approximable quotients is vacuously stable. We only apply
this to a specific simple, finitely presented group. Bradford's version 2 records the question as "answered in the negative" by them, and says that no example can be finitely presented. Both remarks need the word "sofic":
`H` is finitely presented. When these papers were written no nonsofic group was known.

**A second group.** `brin-2v-is-a-locally-stable-kazhdan-group` proves the same for Brin's group `2V`, without the preprints of Liu and Khanh. It rests on results of this repository on `2V`; the main one is proved in Lean.

**Trust.** Nonsoficity of `H` is due to OpenAI. Nonhyperlinearity of `H` is deduced in this graph from a 2026 preprint of J. Liu, and finite presentation is from a 2026 preprint of H. V. Khanh; see `binary-leavitt-is-fp-simple-kazhdan-nonhyperlinear`, also for simplicity and property (T). The group is stable for a degenerate reason: it has no almost homomorphisms except trivial ones.
