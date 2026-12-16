---
rg: 2
id: function-fields-from-mod-p-milnor-k-theory
kind: claim
title: In characteristic p the first two Milnor K-groups modulo p, with their product, determine a function field of dimension at least two over algebraically closed constants (OpenAI)
distinct_from:
  function-fields-from-mod-l-milnor-k-theory: that takes a prime different from the characteristic and recovers only the perfect closure; this takes the characteristic itself and recovers the field.
---

**ESTABLISHED (literature import)** by `function-fields-from-mod-p-milnor-k-theory-citation`. The result is OpenAI's, not ours.

Let `K/k` and `L/k'` be finitely generated field extensions of transcendence degree at least two, with `k` and `k'` algebraically closed,
both of the same characteristic `p > 0`. Let `V_K = K^* / (K^*)^p`. Call an `F_p`-linear isomorphism `V_K -> V_L` *compatible* if its
tensor square carries the span of the elements `[f] tensor [1 - f]` (`f` in `K`, not 0 or 1) onto the same span for `L`. Here `V_K` is
the first Milnor K-group modulo `p`, and `V_K tensor V_K` modulo that span is the second.

**Theorem.** Every compatible isomorphism is a scalar in `F_p^*` times the map induced by a unique field isomorphism `K -> L`, and this
isomorphism carries `k` to `k'`.

**What it gives us.**

These data see more than the absolute Galois group does. That group does not change under purely inseparable extensions, so it cannot
tell `K` from another function field with the same perfect closure, and such fields exist. The example below shows again
that the Fermat surface of degree `p + 1` is unirational; this was first proved by Shioda, according to [arXiv:1211.0138](https://arxiv.org/abs/1211.0138). For `p >= 3` take the surface `a^p b + a b^p = c^p + c`, which is the Fermat surface of degree
`p + 1` in other coordinates, and let `K` be its function field. Put `t^p = c/a` and `r = (t - b)/a`. The equation becomes
`a (r + r^p) = t - t^(p^2)`. So `a`, `b = t - a r` and `c = a t^p` lie in `k(r, t)`, while `t^p` and `r^p` lie in `K`. Hence `K` has the same
absolute Galois group as the rational function field `k(r, t)`. But `K` is not rational, because a smooth surface of degree at least
four is not. The two K-groups modulo `p`, with their product, tell these two fields apart. No page of ours uses the theorem so far.

**What it does not say.** Nothing for transcendence degree one, and nothing over constants that are not algebraically closed.

Source: OpenAI, *Reconstruction from Milnor K-theory modulo the characteristic*, 5 October 2026, https://github.com/openai/math/tree/main/preprints/Reconstruction-from-Milnor-K-theory-modulo-the-characteristic-October-5-2026
