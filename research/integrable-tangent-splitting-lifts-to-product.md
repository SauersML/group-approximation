---
rg: 2
id: integrable-tangent-splitting-lifts-to-product
kind: claim
title: If the tangent bundle of a compact Kähler manifold is a direct sum of two integrable holomorphic subbundles, the universal cover is a product with these as tangent directions (OpenAI)
---

**ESTABLISHED (literature import)** by `integrable-tangent-splitting-lifts-to-product-citation`. The result is OpenAI's, not ours.

A holomorphic subbundle of the tangent bundle is *integrable* if its local holomorphic sections are closed under the Lie bracket.

**Theorem.** Let `X` be a compact connected Kähler manifold of dimension at least two, and let `T_X = E_1 + E_2` be a direct sum of two integrable holomorphic subbundles of positive ranks. Let `pi` be the universal
covering map of `X`. Then there are connected and simply connected complex manifolds `Y_1`, `Y_2` and a biholomorphic map from the universal cover to `Y_1 x Y_2` that carries `pi^*E_1` to the tangent directions
of `Y_1` and `pi^*E_2` to those of `Y_2`. In particular the dimension of `Y_i` is the rank of `E_i`.

**What it gives us.**

- *The fundamental group embeds in `Aut(Y_1) x Aut(Y_2)`.* A deck transformation `(a, b)` of `Y_1 x Y_2` preserves both lifted subbundles, so `a` has derivative zero along the connected `Y_2` and `b` along the
  connected `Y_1`; hence `a` depends on the first coordinate only and `b` on the second only.
- By the paper, integrability holds automatically if `X` is projective and not uniruled (a theorem of Höring). So there every holomorphic splitting into two subbundles of positive
  ranks comes from a product decomposition of the universal cover.

**What it does not say.** It is not claimed that a finite cover of `X` is a product. Integrability is a hypothesis; the introduction recalls an example of Beauville, on the product of an abelian surface and a projective line,
where one summand is not integrable. Splittings into more than two summands are not part of the theorem.

Source: OpenAI, *Universal-cover splitting for compact Kähler manifolds*, 23 September 2026, https://github.com/openai/math/tree/main/preprints/Universal-cover-splitting-for-compact-Kahler-manifolds-September-23-2026
