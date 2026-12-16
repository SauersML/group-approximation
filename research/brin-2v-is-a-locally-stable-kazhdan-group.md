---
rg: 2
id: brin-2v-is-a-locally-stable-kazhdan-group
kind: claim
title: "Brin's group 2V is infinite, finitely presented and simple, has property (T), and is stable in permutations and in the Hilbert-Schmidt norm"
distinct_from:
  locally-stable-kazhdan-groups-exist-without-sofic: "that is the unit group of the binary Leavitt algebra, and rests on the internality theorem; this is another group, and does not"
  brin-2v-is-fp-simple-with-trivial-tracial-models: "that says that all exact homomorphisms to tracial ultraproducts are trivial; this adds property (T) and draws the conclusion for almost homomorphisms"
---

**ESTABLISHED, given results of this repository on `2V`,** by `brin-2v-is-a-locally-stable-kazhdan-group-proof`.

`2V` is infinite, finitely presented and simple and has property (T). Moreover:

1. For every sequence of maps `phi_n : 2V -> Sym(k_n)` such that the normalized Hamming distance of `phi_n(gh)` and `phi_n(g) phi_n(h)` tends to `0` for all `g, h`, the distance of `phi_n(g)` from `1` tends to `0` for every `g`. So `2V` is stable in permutations.
2. The same holds for maps to `U(k_n)` and the normalized Hilbert--Schmidt norm. So `2V` is Hilbert--Schmidt stable.

In both cases the trivial homomorphisms correct the maps, so `2V` is also locally stable in both senses.

**The question.** H. Bradford, *Local permutation stability*, arXiv:2211.15249v2, Question 6.7, attributed to A. Lubotzky: "Does there exist a finitely generated locally stable group with Kazhdan's Property (T)?" For infinite groups, with no assumption of soficity, the answer is yes, for a degenerate reason: all almost homomorphisms are
almost trivial. That groups without nontrivial approximable quotients are stable, and that a group that is not sofic yields an infinite group with property (T) of this kind, is due to F. Fournier-Facio, arXiv:2512.09180, Proposition B. What is added here is a specific group that is also simple.

For infinite sofic groups the answer is no (Fournier-Facio, Gerasimova and Spaas, arXiv:2307.13155). Bradford's version 2 says that the question "is answered in the negative" and that no example is finitely presented. Both remarks rest on theorems about sofic groups; no group that is not sofic was known then. The history is at `locally-stable-kazhdan-groups-exist-without-sofic`.

**Why a second example.** That claim is about the unit group of the binary Leavitt algebra. Its Hilbert--Schmidt half rests on the internality theorem for commutants of Kazhdan groups, and finite presentation there is from a further preprint of 2026. For `2V` neither is used. What is used is `brin-2v-is-fp-simple-with-trivial-tracial-models`
and `brin-2v-has-kazhdan-t`, results of this repository. The main point, that all models of `2V` are trivial, is proved in Lean without assumptions (`GroupApproximation/TwoTapes/Solution.lean`); the deduction here is not.
