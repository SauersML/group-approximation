---
rg: 2
id: groups-with-a-fair-vote-are-abelian-proof
kind: route
title: "Each voter's influence is a normal subgroup, relabelling can't move it, so the two voters commute with themselves"
target: groups-with-a-fair-vote-are-abelian
requires: []
---

Let `H = m(G × 1)` and `K = m(1 × G)`, two subgroups of `G`.

**1. Three facts.**
- `H` and `K` commute element by element, because `(g,1)` and `(1,h)` commute in `G × G`.
- `G = H K`, because `g = m(g,g) = m(g,1) m(1,g)`.
- `K = t H t^-1`, by the first condition.

**2. Relabelling does nothing.** `H` is normalized by `H` and centralized by `K`, so it is normal in `G = H K`. As `t` lies in `G`, we get `K = t H t^-1 = H`.

**3. Everything commutes.** So `H` commutes with itself, element by element, and `G = H K = H` is abelian.

**4. Square roots.** Put `a(g) = m(g,1)`, a homomorphism. As `G` is abelian, `m(1,g) = t a(g) t^-1 = a(g)`, so `g = m(g,g) = a(g)^2`, and `a(g)` is a square root of `g`. If `x^2 = 1`, then `x = a(x)^2 = a(x^2) = a(1) = 1`. So two square roots of the same element are equal. Finally `m(g,h) = a(g) a(h) = a(gh)`, the square root of `gh`. QED

Steps 1 to 3 use only that `g → m(g,g)` is onto, not that it is the identity.
