---
rg: 2
id: coarse-novikov-fails-for-bounded-geometry
kind: claim
title: "The coarse assembly map is not rationally injective for some coarse disjoint union of finite graphs of bounded degree (OpenAI)"
distinct_from:
  novikov-conjecture-for-all-groups: "that is about closed manifolds and groups; this is about metric spaces, and the space here is not a group."
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*A counterexample to the coarse Novikov conjecture*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-counterexample-to-the-coarse-Novikov-conjecture-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** There are a uniformly discrete metric space `X` of bounded geometry, namely a coarse disjoint union of finite connected graphs of uniformly bounded degree, and an element of infinite order in the
coarse K-homology `KX_1(X)` that the coarse assembly map `KX_1(X) -> K_1(C*(X))` sends to 0. Here `C*(X)` is the Roe algebra: the norm closure of the locally compact operators of finite propagation.

**The question it answers.** The coarse Novikov conjecture for spaces of bounded geometry. Before, counterexamples were known only without bounded geometry (Yu). It is true for spaces that embed coarsely into a Hilbert space (Yu).

**What it gives us.** Bounded degree alone does not make large-scale index theory faithful. For groups: a proof of the Novikov conjecture by descent from the coarse conjecture must use
something about Cayley graphs that this space does not have; bounded degree alone is not enough. To replace the Roe algebra by the maximal one does not help: for some such space the map to its K-theory is not rationally injective either (`maximal-coarse-assembly-not-injective`).

**What it leaves open.** Whether some finitely generated group, with its word metric, has a coarse assembly map that is not rationally injective. The theorem does not say so, and it does not touch `novikov-conjecture-for-all-groups`.
