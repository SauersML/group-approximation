---
rg: 2
id: sln-z-dense-double-frobenius-iff-finite-index-proof
kind: route
title: The identity matrix is almost fixed by the subgroup, so by the gap it is almost fixed by the closure; a thin subgroup has a closure of finite index
target: sln-z-dense-double-frobenius-iff-finite-index
requires: [blsw-real-lattice-frobenius-stability, sln-z-thin-codense-tau-pair, stable-equalizers-are-exactly-the-visible-subgroups, thom-sl-and-sp-over-z-flexibly-p-stable]
---
## 1. Theorem 1

Let `f_k : G -> U(d_k)` be as in the definition of "Frobenius approximated". Then `f_k alpha` and `f_k beta` are asymptotic homomorphisms of `L`. By stability there are representations `a_k, b_k : L -> U(d_k)` with `|f_k(alpha(g)) - a_k(g)|_F -> 0` and `|f_k(beta(g)) - b_k(g)|_F -> 0` for every `g` in `L`.

`L` acts on the matrices of size `d_k` by `g.x = a_k(g) x b_k(g)^*`. This is a unitary representation of finite dimension for the inner product `Tr(xy^*)`, whose norm is the Frobenius norm. For the identity matrix `1`

`|g.1 - 1|_F = |a_k(g) - b_k(g)|_F`.   (1)

For `s` in `S` we have `alpha(s) = beta(s)`, so (1) tends to 0. Let `w_k` be the projection of `1` to the `H`-fixed matrices. The gap, applied to `1 - w_k`, gives `|1 - w_k|_F <= c^(-1) max_(s in S) |s.1 - 1|_F -> 0`. (The vector `1` has norm `sqrt(d_k)`, which may tend to infinity; the inequality is linear, so this does no harm.) If `g` fixes all `H`-fixed vectors, then `|g.1 - 1|_F <= 2|1 - w_k|_F -> 0`. By (1), `|f_k(alpha(g)) - f_k(beta(g))|_F -> 0`, hence `f_k(alpha(g)beta(g)^(-1)) -> 1`, and `alpha(g) = beta(g)`. QED

## 2. Facts on SL_n(Z), n >= 3

Let `L = SL_n(Z)`, `n >= 3`.

**(a)** Every unitary representation of `L` of finite dimension factors through some `SL_n(Z/q)`, and every subgroup of finite index contains the kernel of some `L -> SL_n(Z/q)` (`sln-z-thin-codense-tau-pair`, item 1). So an element fixes all `H`-fixed vectors in all representations of finite dimension if and only if it lies in the profinite closure `cl(H)`: if `g` is in `HK` for all normal `K` of finite index, it acts as an element of `H`; if not, it moves the vector `1_(HK)` of `l^2(L/K)`.

**(b)** *A finitely generated Zariski-dense subgroup `H_0` has a gap.* Let `S` be a finite symmetric generating set. By Bourgain and Varju, Theorem 1, the Cayley graphs of the images `pi_q(H_0)` with respect to `pi_q(S)` are expanders, uniformly over all integers `q`. By Cheeger's inequality there is `e > 0`, independent of `q`, with `sum_S |sv - v|^2 >= e|v|^2` for all `v` in `l^2(pi_q(H_0))` orthogonal to the constants. Every irreducible representation of the finite group `pi_q(H_0)` occurs in the regular one, and the sum over `S` is additive over orthogonal summands. So the inequality holds for all vectors orthogonal to the fixed vectors in every unitary representation of `pi_q(H_0)`, and there `max_S |sv - v| >= (e/|S|)^(1/2)|v|`. With (a) this is the gap.

**(c)** *The profinite closure of a Zariski-dense subgroup has finite index in `L`.* By (d), whose proof does not use (c), we may take a finitely generated one, `H_0`. The profinite topology on `L` is the congruence topology by (a). By strong approximation for Zariski-dense subgroups (Matthews, Vaserstein and Weisfeiler; Nori; Weisfeiler) the closure of `H_0` in `SL_n` of the profinite integers is open.

**(d)** *A Zariski-dense subgroup `H` contains a finitely generated Zariski-dense subgroup.* For finitely generated `U <= H` let `Z(U)` be the Zariski closure. Choose `U` with `dim Z(U)` maximal, and let `Z_0` be the identity component of `Z(U)`. For `h` in `H` the group `Z(<U,h>)` contains `Z(U)` and has the same dimension, so its identity component is `Z_0`, and `h` normalizes `Z_0`. Since `H` is Zariski-dense, `Z_0` is normal in `SL_n`. A connected normal algebraic subgroup of `SL_n` is trivial or `SL_n`. If `Z_0` is trivial, all finitely generated subgroups of `H` are finite. The orders of the finite subgroups of `SL_n(Z)` are bounded (Minkowski), so `H` is finite, and not Zariski-dense. So `Z_0 = SL_n` and `U` is Zariski-dense.

**(e)** *If two homomorphisms from `L` agree on `H`, and the conclusion of Theorem 1 holds for them and for all finitely generated Zariski-dense subgroups of `L`, they agree on `cl(H)`.* Take `H_0` in `H` as in (d). They agree on `cl(H_0)`, which has finite index by (c), so contains a normal subgroup `K` of finite index. They agree on `H` and on `K`, so on `HK`, which contains `cl(H)`. And `cl(H)` contains `cl(H_0)`, so it has finite index.

## 3. Theorem 2

Let `n >= 4`. `SL_n(R)` is a simple group of real rank `n - 1 >= 3`, and it is not of Hermitian type. So `L` is Frobenius stable by Theorem 1.3 of Bader, Lubotzky, Sauer and Weinberger (`blsw-real-lattice-frobenius-stability`, item 5). The last statement of Theorem 2 follows from Theorem 1 with (a), (b) and (e).

*2 implies 1, and 3 implies 1.* The two embeddings of `L` in the double agree exactly on `H`, by the normal form theorem. In the HNN extension the inclusion of `L` and its conjugate by `t` agree exactly on `H`, by Britton's lemma. If the group is Frobenius approximated, the last statement of Theorem 2 gives `cl(H) = H`, and this has finite index.

*1 implies 4.* Let `H` have finite index and let `N` be a normal subgroup of finite index of `L` that lies in `H`. In `D = L *_H L` the two copies of `N` are the same, and `N` is normal in `D`. The quotient `D/N` is the double of the finite group `L/N` over `H/N`. This is residually finite (it is virtually free). An element of `D` outside `N` survives in `D/N`, so in a finite quotient of it. An element `x != 1` of `N` survives under the map `D -> L` that is the identity on both copies, and `L` is residually finite. So `D` is residually finite. The same argument works for the HNN extension: `D/N` is an HNN extension of the finite group `L/N` over `H/N`, and `D -> L` sends `t` to 1.

*4 implies 2 and 3.* Let `D` be countable and residually finite, `D = {1, x_1, x_2, ...}`. Let `f_k` be the regular representation of a finite quotient of `D` in which `x_1,...,x_k` survive. If `x` survives in a finite group of order `m`, then in the regular representation `|x - 1|_F = sqrt(2m) >= 2`. So `D` is Frobenius approximated. In particular, the double is residually finite if and only if the HNN extension is, since both are equivalent to 1. QED

## 4. Theorem 3

Let `n >= 6`. By Thom's Theorem A(i), `L` is flexibly stable in permutations. `L` is residually finite, so sofic. Let `H_0` be a finitely generated Zariski-dense subgroup. By (b) it has a gap, so by items 1 and 4 of `stable-equalizers-are-exactly-the-visible-subgroups` two homomorphisms from `L` to a sofic group that agree on `H_0` agree on `cl(H_0)`. With (e) they agree on `cl(H)` if they agree on `H`. The rest is as in Section 3; residually finite groups are sofic. QED

## 5. The remarks

*Finite presentation.* `L` is finitely presented, so the double over a finitely generated subgroup is. `SL_n(Z)`, `n >= 2`, contains free Zariski-dense subgroups by Tits, and with (d) such subgroups of finite rank; they have infinite index for `n >= 3`, because a subgroup of finite index contains `Z^2`.

*Operator norm.* This remark is not part of the theorems. `symmetric-double-weak-mf` applies to all doubles of residually finite groups.
