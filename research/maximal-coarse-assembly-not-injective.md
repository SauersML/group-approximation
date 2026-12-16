---
rg: 2
id: maximal-coarse-assembly-not-injective
kind: claim
title: For some coarse disjoint union of finite graphs of bounded degree the maximal coarse assembly map is not rationally injective (OpenAI)
distinct_from:
  fp-simple-group-not-coarsely-embeddable-in-hilbert-space: that is about one group and the conjecture with coefficients; this is about a sequence of finite graphs and the kernel of the coarse map without coefficients.
---

**ESTABLISHED (literature import)** by `maximal-coarse-assembly-not-injective-citation`. The result is OpenAI's, not ours.

There are finite connected graphs `X_1, X_2, ...` with one common bound on the degrees, a coarse disjoint union `X` of them (a metric that
restricts to the path metric on each graph, while different graphs move apart), and a class `alpha` of infinite order in the coarse
K-homology `KX_1(X)` with

    mu_max(alpha) = 0,    mu_max : KX_1(X) -> K_1(C*_max(X)),

where `C*_max(X)` is the maximal Roe algebra. So `mu_max` is not injective even after tensoring with `Q`.

**What it gives us.**

- The reduced coarse assembly map factors through the maximal one, so `alpha` is in its kernel as well: neither version of the rational
  coarse Novikov conjecture holds for all spaces of bounded geometry.
- `X` has no fibred coarse embedding into a Hilbert space, because Chen, Wang and Yu proved the maximal coarse Baum--Connes conjecture for
  spaces with such an embedding. This is our inference from the two theorems. It is stronger than saying that `X` does not embed coarsely into a Hilbert space.
- The graphs are made from discrete 3-dimensional tori and finite quotients of `SL_3(Z)`. A sequence of finite graphs, exactly the kind of
  object we use as finite models, can lose topological information of infinite order in its operator algebra.

**What it does not say.** Nothing about a single group: `X` is not a group, and the Novikov conjecture for groups is not touched. The failure for reduced
assembly alone is an earlier paper of OpenAI, *A counterexample to the coarse Novikov conjecture*, 23 September 2026.

Source: OpenAI, *Failure of rational injectivity for maximal coarse assembly*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Failure-of-rational-injectivity-for-maximal-coarse-assembly-October-5-2026
