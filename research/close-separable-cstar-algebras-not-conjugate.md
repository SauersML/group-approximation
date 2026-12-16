---
rg: 2
id: close-separable-cstar-algebras-not-conjugate
kind: claim
title: Separable C*-algebras on one Hilbert space can be arbitrarily close without being conjugate by any unitary (OpenAI)
distinct_from:
  stw99-problem-xcix-z-stability-kadison-kastler: that asks whether Z-stability passes to algebras that are close enough; this shows that close algebras need not be conjugate.
---

**ESTABLISHED (literature import)** by `close-separable-cstar-algebras-not-conjugate-citation`. The result is OpenAI's, not ours.

Let `d_KK(A,B)` be the Kadison--Kastler distance: the Hausdorff distance between the unit balls of `A` and `B` in operator norm. For
every `eps > 0` there are a separable Hilbert space `H` and unital, norm-separable C*-algebras `A, B` in `B(H)` with the same identity
such that `d_KK(A,B) < eps` and `A'' = B''`, but no unitary `u` on `H` satisfies `u A u* = B`.

**What it gives us.**

- For `stw99-problem-xcix-z-stability-kadison-kastler` (does Z-stability pass to close algebras?): the simplest proof one could hope for,
  "close algebras are conjugate, so they share everything", is not available for separable algebras in general. It is available for
  nuclear ones, by Christensen, Sinclair, Smith, White and Winter.
- By the same theorem on nuclear algebras, the examples with small `eps` are not nuclear.
- The way it is made can be reused: Proposition 2.1 and Corollary 2.4 turn two subalgebras `P, Q` of a separable algebra `D` with trivial centre
  into algebras of convergent sequences. No unitary conjugates these if a certain tensor norm identity relative to `D` holds for `P` and fails
  for `Q`.

**What it does not say.** It does not say that `A` and `B` are not isomorphic; the paper says that it makes no such assertion. It is not a counterexample for von
Neumann algebras: OpenAI's *Universal strong Kadison--Kastler stability*, 23 September 2026, proves the conjecture there.

Source: OpenAI, *Close Separable C*-Algebras Without Spatial Conjugacy*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Close-Separable-Cstar-Algebras-Without-Spatial-Conjugacy-October-5-2026
