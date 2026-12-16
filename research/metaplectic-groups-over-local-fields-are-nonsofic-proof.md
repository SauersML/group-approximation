---
rg: 2
id: metaplectic-groups-over-local-fields-are-nonsofic-proof
kind: route
title: Choose a totally real field with one place over p and completion F, and an element of its K_2 whose norm residue symbols are trivial at all other finite places
target: metaplectic-groups-over-local-fields-are-nonsofic
requires:
  - finite-by-sl6-s-integer-lattice-sofic-iff-rf
  - double-covers-over-z-inverse-p-are-nonsofic
---

If the extension splits, then `E = C x SL(d,F)` is sofic, because linear groups are sofic: their finitely generated subgroups are residually finite (Malcev).

Let it be nonsplit. For `F = C` the group `SL(d,F)` is simply connected and every such extension splits. For `F = R` a nonsplit extension contains the universal cover `SL~(d,R)` as the identity component, which is not sofic by `double-covers-over-z-inverse-p-are-nonsofic`. So let `F` be a finite extension of `Q_p` of degree `n`, and let `mu(F)` be its group of roots of unity.

**1. Reduction to a prime.** By Moore, the topological central extensions of `SL(d,F)` by `C` correspond to the homomorphisms `phi : mu(F) -> C`, and the symbol is `c(a,b) = phi((a,b)_F)`. Let `C_0` be the image of `phi`; it is not trivial. The extension comes from an extension `E_0` by `C_0`, which is a subgroup of `E`. So we may assume that `phi` is onto. Then `C` is cyclic. Let `r` be a prime divisor of its order, `C -> Z/r` a surjection, and `E'` the quotient of `E` by the kernel of this map; its symbol is given by a surjection `phi' : mu(F) -> Z/r`.

**2. The number field.** Let `F = Q_p(theta)` and let `h` be the minimal polynomial of `theta`, of degree `n`. Choose a monic polynomial `h'` with rational coefficients that is close to `h` in the `p`-adic topology and close to `(x-1)(x-2)...(x-n)` in the real topology. If it is close enough, then `h'` has `n` real roots, it is irreducible over `Q_p`, and by Krasner's lemma `Q_p[x]/h' = F`. Let `K = Q[x]/h'`. It is totally real, and it has one place `v` above `p`, with `K_v = F`. The roots of unity in `K` are `1` and `-1`. Let `S` consist of `v` and the archimedean places. The ring of `S`-integers is `O_K[1/p]`.

**3. An element of K_2.** By Moore the sequence

`K_2(K) -> direct sum over the places w that are not complex of mu(K_w) -> mu(K) -> 1`

is exact. (Moore's Theorem 7.4 is the dual statement about characters. Exactness follows, because these are discrete abelian groups.) The first map is given by the norm residue symbols, and the second one sends `(x_w)` to the product of the `x_w^(m_w/2)`, with `m_w` the order of `mu(K_w)`. Let `x_v` be a generator of `mu(K_v)`, let `x_w = x_v^(m_v/2) = -1` for one real place `w`, and let `x_w = 1` at all other places. This is in the kernel of the second map. So there are `a_i, b_i in K^*`, `i = 1..k`, such that the product of the `(a_i,b_i)_w` is a generator of `mu(F)` for `w = v` and is 1 for every finite `w != v`.

**4. No virtual splitting.** Let `Upsilon` have finite index in `SL(d,O_K[1/p])`, and suppose that its preimage in `E` is residually finite. As in Section 4 of `double-covers-over-z-inverse-p-are-nonsofic-proof`, the preimage in `E'` of some subgroup of finite index splits. We apply Sections 1 and 2 of that proof to the preimage of `SL(d,K)` in `E'`. The symbol of this preimage is `phi'((a,b)_v)`, by (2.1) there and compatibility. So by (2.2) and (2.1) there, for a large finite set `T` of finite places `w != v`,

`product over i of phi'((a_i,b_i)_v) = product over w in T of phi_w( product over i of (a_i,b_i)_w )`.

The left side is the image of a generator of `mu(F)` under the surjection `phi'`, so it is not trivial. The right side is trivial. This is a contradiction.

**5. Conclusion.** If the preimage of `Upsilon` in `E` were sofic, it would be residually finite by item 1 of `finite-by-sl6-s-integer-lattice-sofic-iff-rf`. So it is not sofic, and neither is `E`. For the example take `F = Q_p` and `K = Q`.
