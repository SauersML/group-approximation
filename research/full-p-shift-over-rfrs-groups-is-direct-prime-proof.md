---
rg: 2
id: full-p-shift-over-rfrs-groups-is-direct-prime-proof
kind: route
title: Points fixed by the kernel of a map to Z form a direct factor of a full Z-shift, and this climbs down the whole tower
target: full-p-shift-over-rfrs-groups-is-direct-prime
requires: []
---
`X^L` is the set of points of `X` fixed by a subgroup `L`. The homeomorphism gives `(A^G)^L = X^L x X'^L`, and `(A^G)^L` is the set of functions on `L\G` with values in `A`. All these sets are finite when `L` has finite index, and nonempty, since `A^G` has fixed points.

**Over `Z`.** Let `D^Z = P x P'` equivariantly, `D` finite. Then `P` has `c^k` points fixed by `kZ`, for all `k >= 1`, where `c` is the number of fixed points of `P`.
- Let `z'` be a fixed point of `P'`. The map `(z, w) -> (z, z')` of `D^Z` to itself is a block map and equals its own square, and its image is a copy of `P`. So `P` is the set of points fixed by a block map, hence of finite type. The same holds for `P'`.
- So there are nonnegative integer matrices with nonzero eigenvalues `l_1, ..., l_a` and `m_1, ..., m_e` such that `P` and `P'` have `sum l_i^k` and `sum m_j^k` points fixed by `kZ`. Therefore `sum over i, j of (l_i m_j)^k = |D|^k` for all `k >= 1`. Power sums determine a finite family of
  nonzero numbers, so there is only one product. So `a = e = 1`, and `P` has `l_1^k` points fixed by `kZ`. For `k = 1` this is `l_1 = c`.

**One step.** Let `L` have finite index in `G`, let `f: L -> Z` be onto, `k >= 1`, and `L' = f^(-1)(kZ)`. Then `|X^(L')| = |X^L|^k`.
- Let `M` be the kernel of `f`. The group `L/M = Z` acts on `(A^G)^M`, the functions on `M\G`. It acts on `M\G` freely, with `[G:L]` orbits, because `gM = Mg` for `g` in `L`. So `(A^G)^M` is the full `Z`-shift with alphabet `D = A^[G:L]`, and it equals `X^M x X'^M`, equivariantly for `Z`.
- The points of `X^M` fixed by `Z` and by `kZ` are `X^L` and `X^(L')`. Apply the statement over `Z`.

**Down the tower.** Let `M` be the kernel of `G_i -> H_1(G_i; Z)/torsion = Z^m`. By hypothesis `M <= G_(i+1)`. Choose subgroups `G_i = K_0 > K_1 > ... > K_t = G_(i+1)`, each normal in the one before with quotient of prime order `q_j`; this is possible because `G_i/G_(i+1)` is a finite abelian group. Each `K_j` contains `M` and
`K_j/M` is a subgroup of finite index in `Z^m`, so it is free abelian. So the map `K_j -> K_j/K_(j+1) = Z/q` lifts to a map `K_j -> K_j/M -> Z`. Its image is `dZ` with `d` prime to `q`; divide by `d`. The new map `f` is onto `Z`, and `f^(-1)(qZ) = K_(j+1)`. By the step above
`|X^(K_(j+1))| = |X^(K_j)|^[K_j : K_(j+1)]`. Multiplying up, `|X^(G_i)| = |X^G|^[G:G_i] = b^[G:G_i]` for all `i`. And `b b' = |(A^G)^G| = |A|`. This is item 1.

**Item 2.** Points fixed by some `G_i` are dense in `A^G`: for a finite `F` in `G` the tower gives an `i` with `G_i` disjoint from `{f h^(-1) : f != h in F}`, so `F` maps injectively to `G_i\G`, and every pattern on `F` extends to a point fixed by `G_i`. The projection to `X` is continuous, onto and equivariant, so such points are dense in
`X` too. If `b = 1`, then `X^(G_i)` is one point for every `i`, and it is the `G`-fixed point. So `X` is a point. The converse is clear.

**Items 3 and 4.** If `n = uv` with `u, v > 1`, then `[n]^G = [u]^G x [v]^G`. If `n` is prime and `[n]^G = X x X'`, then `b b' = n`, so `b` or `b'` is 1, and that factor is a point. If `[n]^G` is a product of `k` nontrivial flows, then each of them has at least two `G`-fixed points by item 2, and the product
of these numbers is `n`. So `k` is at most the number of prime factors of `n`, counted with multiplicity. (Direct factors of a subshift are subshifts: Meyerovitch, Proposition 3.1.) []
