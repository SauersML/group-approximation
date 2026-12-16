---
rg: 2
id: function-fields-from-mod-l-milnor-k-theory
kind: claim
title: The first two Milnor K-groups modulo a prime l, with their product, determine a function field of dimension at least two over algebraically closed constants up to perfect closure (OpenAI)
distinct_from:
  function-fields-from-mod-p-milnor-k-theory: that takes the K-groups modulo the characteristic and recovers the field itself; this takes a prime different from the characteristic.
---

**ESTABLISHED (literature import)** by `function-fields-from-mod-l-milnor-k-theory-citation`. The result is OpenAI's, not ours.

Let `l` be a prime, and let `K/k` and `L/k'` be finitely generated field extensions of transcendence degree at least two, with `k` and
`k'` algebraically closed of characteristic different from `l`. Let `V_K = K^* / (K^*)^l`. Call an `F_l`-linear isomorphism `V_K -> V_L`
*compatible* if its tensor square carries the span of the elements `[f] tensor [1 - f]` (`f` in `K`, not 0 or 1) onto the same span for
`L`. Here `V_K` is the first Milnor K-group modulo `l`, and `V_K tensor V_K` modulo that span is the second; compatible means that the
product is respected.

**Theorem.** Every compatible isomorphism comes, up to one scalar in `F_l^*`, from a field isomorphism of the perfect closures that carries `k`
to `k'`. The field isomorphism is unique in characteristic zero and unique up to powers of Frobenius in positive characteristic. In
particular the two characteristics and the two transcendence degrees agree.

**What it gives us.**

A direct consequence, for absolute Galois groups. Let `l` be different from both characteristics. Since `k` contains the `l`-th roots of
unity, Kummer theory gives `V_K = H^1(G_K, Z/l)`, and by Merkurjev--Suslin the span above is the kernel of the cup product into
`H^2(G_K, Z/l)`. So a continuous isomorphism of the absolute Galois groups `G_K` and `G_L` gives a compatible isomorphism, and the perfect
closures of `K` and `L` are isomorphic. The theorem says that the cup product in degree one is already enough: a very small part of the
group remembers the field up to perfect closure.

**What it does not say.** Nothing for function fields of curves (transcendence degree one), and nothing over fields of constants that are not
algebraically closed.

Source: OpenAI, *Reconstruction of Function Fields from Mod-ell Milnor K-Theory*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Reconstruction-of-Function-Fields-from-Mod-ell-Milnor-K-Theory-October-5-2026
