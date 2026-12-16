---
rg: 2
id: simple-groups-fail-direct-finiteness-proof
kind: route
title: Embed the hyperbolic counterexamples in simple groups, together for the Kazhdan case and one by one for the finitely presented case
target: simple-groups-fail-direct-finiteness
requires:
  - direct-finiteness-fails-in-every-positive-char
  - countable-group-embeds-in-fg-simple-kazhdan-group
  - hyperbolic-groups-satisfy-boone-higman
  - stable-finiteness-failure-refutes-surjunctivity
  - strict-rule-pairs-pass-to-product-alphabets
  - sofic-groups-are-surjunctive
---
For every prime `p` let `G_p` be the finitely presented torsion-free hyperbolic group of the first premise, with `ab = 1`,
`ba != 1` in `F_p[G_p]`. If `G_p` embeds in `K`, then `F_p[G_p]` is a unital subring of `F_p[K]`, so `F_p[K]` is not directly
finite, and by the fourth premise `K` has an injective, non-surjective automaton on `p` symbols.

1. The direct sum of the groups `G_p` over all primes is countable. By the second premise it embeds in a finitely generated
   infinite simple group `Q` with property (T). So `F_p[Q]` is not directly finite for every `p`. For `m >= 2` take a prime `p`
   dividing `m`. By the fifth premise, failure of surjunctivity over `p` symbols gives failure over `p (m/p) = m` symbols.
2. By the third premise (Belk, Bleak, Matucci and Zaremsky) the hyperbolic group `G_p` embeds in a finitely presented simple
   group `S_p`. It is infinite because `G_p` is: `G_p` is torsion-free, and not trivial, since `F_p[G_p]` is not commutative.
   Sofic groups are surjunctive (last premise), so `S_p` is not sofic.
