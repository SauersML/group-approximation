---
rg: 2
id: linear-soficity-passes-to-amenable-extensions
kind: claim
title: Over every field, a group with a linear sofic normal subgroup and amenable quotient is linear sofic, and rank models can be amplified so that every nontrivial element of a finite set has displacement at least 1/5
distinct_from:
  relator-width-over-transitive-abelian-extensions: that is about quotients that are affine over abelian normal subgroups; this is the permanence of linear soficity under amenable quotients.
---

Let `K` be a field. A group `G` is *linear sofic over `K`* if there is a function `eps : G - {1} -> (0,1]` such that for every finite `S <= G` and `delta > 0` there are `n` and `phi : S -> GL_n(K)` with

    rk(phi(a) phi(b) - phi(ab)) <= delta n   if a, b, ab in S,        rk(1 - phi(a)) >= eps(a) n   if 1 != a in S.

1. **Amplification.** If `G` is linear sofic over `K`, one can take `eps = 1/5`.
2. **Amenable extensions.** If `E` is normal in `G`, `E` is linear sofic over `K` and `G/E` is amenable, then `G` is linear sofic over `K`.
3. A directed union of groups that are linear sofic over `K` is linear sofic over `K`. A group that is linear sofic over a finite field is weakly sofic.

For `K = C`, items 1 and 2 are due to Arzhantseva and Paunescu (Trans. AMS 369 (2017), arXiv:1212.6780). We include a proof because we need finite fields. No novelty is claimed.
