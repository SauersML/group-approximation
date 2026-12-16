---
rg: 2
id: linear-sofic-separation-one-half-over-every-field
kind: claim
title: Over every field, linear sofic approximations can be chosen with every nontrivial element at rank distance at least one half minus epsilon from the identity
distinct_from:
  classical-unitary-ratio-witnesses-amplify-to-metric-models: that starts from unnormalized ratio witnesses in complex unitary groups; this starts from linear sofic approximations over an arbitrary field and gives the best uniform constant.
  adaptive-tensor-amplification: that amplifies operator-norm separation to separation in the normalized 2-norm; this is about normalized rank over an arbitrary field.
---

Let `K` be a field. For `A` in `GL_n(K)` put `l(A) = rank(A - 1)/n`. A group `N` is **K-linear sofic** if there are numbers `delta_g > 0`, for `g != 1` in `N`, such that for every finite `F` in `N` and every `eps > 0`
there are `n >= 1` and a map `phi : N -> GL_n(K)` with

- `rank(phi(g) phi(h) - phi(gh)) <= eps n` for `g, h` in `F`,
- `l(phi(g)) >= delta_g` for `g != 1` in `F`.

**Claim.**

1. For every `A` in `GL_n(K)` and `m >= 0`: `l((A + 1_n)^(tensor 2^m)) >= 1/2 - (1/2) (1 - l(A))^(2^m)`, where `A + 1_n` is the direct sum of `A` and the identity of the same size.
2. If `N` is K-linear sofic, then for every finite `F` in `N` and every `eps > 0` there are `n >= 1` and `phi : N -> GL_n(K)` with `phi(1) = 1`, with `rank(phi(g) phi(h) - phi(gh)) <= eps n` for `g, h` in `F`, and with
   `l(phi(g)) >= 1/2 - eps` for all `g != 1` in `F`.
3. For no field `K` can `1/2` be replaced by a larger constant that serves all K-linear sofic groups.

**Credit.** Amplifying the rank metric by tensor powers is due to Arzhantseva and Paunescu, arXiv:1212.6780, Section 5, who get `1/4` over `C`. Stolz, arXiv:1309.7830, Theorem 3.13, gets `1/8` over every field. Mallahi-Karai and
Mohammadi Yekta, *Optimal linear sofic approximations of countable groups*, Glasgow Math. J. 67 (2025), arXiv:2112.10111, get `1/2` and show that it is optimal, over fields of characteristic zero. They also show that torsion-free groups reach `1` in
characteristic zero, which is not treated here; for every field, and with the exact value `1 - 1/ord(g)` for each element, see `linear-sofic-approximations-regular-on-cyclic-subgroups`. Their Remark 5.2 says that a part of their proof does not work in positive characteristic and that it would be interesting to see whether the method extends.

Part 3 is mostly theirs as well. In characteristic `2` it is contained in their Theorem C, which computes the best constant of some finite groups in characteristic `p`. The invariant subspace in the proof is their Proposition 6.2, and the averaging over
`(Z/2)^k` is their Proposition 6.4, stated there over `C`.

What we did not find in print (web search of 2026-12-15) is part 2 in positive characteristic.
