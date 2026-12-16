---
rg: 2
id: singer-conjecture-in-dimension-four
kind: claim
title: "The L2-Betti numbers of a closed aspherical 4-manifold vanish outside degree two (OpenAI)"
---
**ESTABLISHED (literature import)** by `singer-conjecture-in-dimension-four-via-openai`. The theorem is due to
OpenAI, [*The Singer conjecture in dimension four*](https://github.com/openai/math/tree/main/preprints/The-Singer-conjecture-in-dimension-four-September-25-2026), 25 September 2026.

**Statement.** Let `Q` be a closed connected aspherical topological 4-manifold or, more generally, a finite connected aspherical
integral Poincare complex of formal dimension four, orientable or not. Then `b_p^(2)` of the universal cover is `0` for every
`p` except `p = 2`. Consequences (their Section 11):
1. `chi(Q) = b_2^(2) >= 0`, with equality exactly if all L2-Betti numbers vanish;
2. `chi(M) >= |sigma(M)|` for closed connected oriented aspherical 4-manifolds `M`, with `sigma` the signature;
3. if `pi_1(Q)` is residually finite, then along a descending chain of finite-index normal subgroups with trivial intersection
   the ordinary Betti numbers divided by the index tend to `chi(Q)` in degree two and to `0` in all other degrees.

**What it gives us.**
- The groups of closed aspherical 4-manifolds have first L2-Betti number `0`. This covers the groups built in
  `fp-groups-as-aspherical-manifold-groups-mod-copies` and `closed-aspherical-n-manifold-generated-by-copies`, in dimension four.
- `no-free-absorption-when-first-betti-vanishes` applies to those of them that are sofic: `L(G)` and `L(G * Z)` are then not
  isomorphic.
- `pdn-groups-have-zero-first-l2-betti-number`: the method gives first L2-Betti number `0` for all Poincare duality groups of
  dimension at least 3, also when they are not finitely presented.
- `hyperbolic-rfrs-pd4-groups-have-positive-euler`: for these groups the inequality in 1 is strict.

**Not said.** Dimension four only. In odd dimensions the conjecture asks for vanishing in all degrees, in other even dimensions
outside the middle one.
