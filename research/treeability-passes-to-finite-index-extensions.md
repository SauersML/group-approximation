---
rg: 2
id: treeability-passes-to-finite-index-extensions
kind: claim
title: "A countable Borel equivalence relation is treeable if a subrelation of finite index is (Chen, Tserunyan and Tucker-Drob)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Ruiyuan Chen, Anush Tserunyan and Robin Tucker-Drob, [*Finite index extensions of treeable equivalence relations are treeable*](https://arxiv.org/abs/2610.08986), arXiv 2610.08986v2, 15 October 2026, Theorem 1.2 and Corollary 1.3.

**Statement.** 1. Let `E` be a countable Borel equivalence relation on a standard Borel space and `F` a Borel subrelation such that every class of `E` contains only finitely many classes of `F`. If `F` is Borel treeable, then so is `E`.
2. Let `G` be a locally compact second countable group with an open subgroup `H` of finite index. If all free probability measure preserving actions of `H` have treeable orbit relations on an invariant set of full measure (`H` is strongly treeable), then the same holds for `G`. If `G` is also unimodular, it has fixed price.

**The question it answers.** A question of Jackson, Kechris and Louveau. The answer is yes. The authors say that part 2 resolves a problem raised by Gaboriau.

**What it gives us.** Strong treeability is now known to pass to overgroups of finite index, also for discrete groups. For the other direction of finite extensions, a finite normal subgroup, see `treeable-free-actions-lift-across-finite-normal-extensions`. The proof makes one tree out of finitely many trees on the same vertex set, without choosing one of them.
