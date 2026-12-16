---
rg: 2
id: binary-lamp-degrees-directed-proof
kind: route
title: Products and blocks of pairs are pairs, and each small group acts on its own cosets inside the large set of cosets
target: binary-lamp-degrees-of-all-pairs-are-directed
requires:
  - imitation-order-carries-the-sofic-radical
  - kun-thom-nonsofic-wreath
---

**1.** Put `Q = Q_1 x Q_2` and `Gamma = Gamma_1 x Gamma_2`. A product of two groups with property (T) has property (T) (Bekka, de la Harpe and Valette, *Kazhdan's property (T)*, Proposition 1.7.6). `Gamma` is not normal in `Q`, since `Gamma_1` is not normal in `Q_1`. If `t Gamma_1 t^(-1)` is contained in `Gamma_1`, then `(t, 1)` conjugates `Gamma` into itself, and similarly for the second factor. So the elements that conjugate `Gamma` into itself generate `Q`. `Q` is residually finite, as a product of two residually finite groups.

The subgroup `Q_1 x 1` acts on `Q/Gamma`, and the stabilizer of the coset `Gamma` in it is `Gamma_1 x 1`. So the orbit of this coset is `Q_1/Gamma_1` as a set with an action of `Q_1`. The configurations with support in this orbit, together with `Q_1 x 1`, form a subgroup of `W(Gamma < Q)` that is isomorphic to `W(Gamma_1 < Q_1)`. The same holds for the second factor.

**2.** If all degrees are equal, none is strictly below another. Conversely suppose that none is strictly below another, and take two pairs. By part 1 both lamp groups are below the lamp group `W` of the product pair. As neither is strictly below `W`, `W` is below each of them. As the order is transitive, the two lamp groups are below each other.

**3.** The large group of `W(q, r, d)` is `Q = EL_r(F_q[x_1^(+-1), ..., x_d^(+-1)]) x| SL_d(Z)`, and `Gamma = EL_r(F_q[x_1, ..., x_d])`. Let `Q'` and `Gamma'` be the groups for `(q', r', d')`. Matrices of size `r` are blocks of matrices of size `r'`, and `SL_d(Z)` acts on the first `d` variables. So `Q` is a subgroup of `Q'`. Let `g` in `Q` lie in `Gamma'`. Then its part in `SL_d(Z)` is trivial, and it is a matrix of size `r` and determinant `1` with entries in `F_q[x_1^(+-1), ..., x_d^(+-1)]` that are polynomials. So `g` is in `SL_r(F_q[x_1, ..., x_d])`, which is `Gamma` by Suslin's theorem (*On the structure of the special linear group over polynomial rings*, 1977), as `r >= 3`. So the stabilizer in `Q` of the coset `Gamma'` is `Gamma`, and as in part 1 `W(q, r, d)` is a subgroup of `W(q', r', d')`.

**4.** Let two lamp groups `W_1` and `W_2` be below a lamp group `W`. If `W` is below both, then `W_1` and `W_2` have the same degree. So if their degrees are different, `W` is not below `W_i` for some `i`, and `W_i` is a nonsofic group strictly below `W`. In characteristic `p` take `W = W(q, r, d)` by part 3, with `F_q` a field that contains the two fields, and `r` and `d` the larger ones of the parameters. For different primes take for `W` the lamp group of the product pair, by part 1. QED
