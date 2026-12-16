---
rg: 2
id: hodge-conjecture-for-powers-of-weil-sixfolds
kind: claim
title: The rational Hodge conjecture holds for all powers of every split Weil abelian sixfold and of every complex abelian variety of dimension at most five with an action of an imaginary quadratic field (OpenAI)
---

**ESTABLISHED (literature import)** by `hodge-conjecture-for-powers-of-weil-sixfolds-citation`. The result is OpenAI's, not ours.

Let `E = Q(u)` be an imaginary quadratic field, `u^2 = -d` with an integer `d > 0`. An *action* of `E` on a complex abelian variety `A` is an embedding of `E` in `End(A) (x) Q` that maps 1 to 1. A rational Riemann form `e` is *compatible* with it if `e(ax, y) = e(x, a' y)` for all `a` in `E`, with `a'` the complex conjugate of `a`. It defines the Hermitian form
`h(x, y) = e(x, uy) + u e(x, y)` over `E` on `H_1(A, Q)`.

**Theorem.** Let `A` have dimension six, with an action of `E` and a compatible polarization whose form `h` has signature `(3,3)` and is *split*: there is a totally isotropic `E`-subspace of dimension three. Then for all `m >= 1` and `p >= 0` every class of type `(p,p)` in `H^(2p)(A^m, Q)` is a rational linear combination of classes of algebraic subvarieties.

**Theorem.** The same holds for every complex abelian variety `A` of dimension at most five on which some imaginary quadratic field acts.

`A` may be a product, and it may have more endomorphisms than `E`.

**What it does not say.** The first theorem needs the rational form `h` to be split; the signature `(3,3)` alone is not enough for it. Abelian varieties of dimension at most five without such an action are not covered on their powers. For `A` itself, without powers, the paper credits the Hodge conjecture in dimension at most five to Markman, with no condition on the action. Nothing is
said about integral classes. OpenAI has withdrawn another paper on Weil classes, *Algebraicity of Weil classes on split abelian eightfolds*; the paper cited here does not cite it.

Source: OpenAI, *Weil classes and Hodge classes on abelian powers*, 6 October 2026, https://github.com/openai/math/tree/main/preprints/Weil-classes-and-Hodge-classes-on-abelian-powers-October-6-2026
