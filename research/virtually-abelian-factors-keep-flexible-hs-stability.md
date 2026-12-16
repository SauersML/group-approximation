---
rg: 2
id: virtually-abelian-factors-keep-flexible-hs-stability
kind: claim
title: The product of a flexibly Hilbert-Schmidt stable group with a virtually abelian group is flexibly Hilbert-Schmidt stable
distinct_from:
  flexible-rounding-glues-across-finite-edge-amalgams: that glues along a finite subgroup; this treats direct products.
  virtual-f2xf2-retract-forbids-flexible-stability: that shows that a product of two groups with virtual free quotients is never flexibly stable; here one factor is virtually abelian.
---
**Claim.** Let G be a finitely generated flexibly Hilbert-Schmidt stable group and B a finitely generated virtually abelian group. Then G x B is flexibly Hilbert-Schmidt stable.

*Flexibly Hilbert-Schmidt stable* means: for all maps s_n: G -> U(d_n) with ||s_n(gh) - s_n(g)s_n(h)||_2 -> 0 for all g, h (normalised Hilbert-Schmidt norm) there are homomorphisms r_n: G -> U(D_n), D_n >= d_n, D_n/d_n -> 1, whose compressions to C^{d_n} satisfy ||p r_n(g) p - s_n(g)||_2 -> 0 for all g.

**Literature (checked 2026-12-15).** For stability in the same dimension, Ioana and Spaas proved more: the product of a Hilbert-Schmidt stable group with an amenable Hilbert-Schmidt stable group is Hilbert-Schmidt stable (quoted as [IS19, Corollary D] in https://arxiv.org/abs/2603.02058, Remark 12). The flexible version for virtually abelian B is an easy variant, and no novelty is claimed.
