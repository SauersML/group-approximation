---
rg: 2
id: gem-not-mf-by-three-mirrors-pf
kind: route
title: Three finite groups at a large angle give a gap, the letter t gives two spaces of equal dimension, and c lies in one of them only
target: gem-not-mf-by-three-mirrors
requires: []
---
## 1. The group

Write `e_ij(r) = 1 + r E_ij`. For different `i, j, k` the commutator of `e_ij(r)` and `e_jk(s)` is `e_ik(rs)`.

- *`f` maps `H` into `H`.* `f` fixes `X_1` and `X_2`. `H` contains `e_32(x)` (commutator of `e_31(x)` and `e_12(1)`) and `e_21(rx)` (commutator of `e_23(1)` and `e_31(rx)`), so also their commutator `e_31(r x^2) = f(e_31(rx))`. And `f` is injective, as `x -> x^2` is injective on polynomials.
- *`chi` is a homomorphism.* Modulo `x` all elements of `H` are upper unitriangular. In `(gh)_31 = g_31 h_11 + g_32 h_21 + g_33 h_31`, modulo `x^2`, the middle term is `0`, `h_11` and `g_33` are `1` modulo `x`, and `g_31`, `h_31` are divisible by `x`. So `chi(gh) = chi(g) + chi(h)`.
- `chi(f(h)) = 0`, as `f(h)` has entries in `x^2` only. And `chi(e_31(x)) = 1`.
- *`z != 1`.* `h z^i -> h z^(i + chi(h))` is an automorphism of `H x <z>`. So `B = (H x <z>) x| <c>` is a semidirect product. The letter `t` belongs to the injective homomorphism `f x id` of the subgroup `H x <z>` of `B`. So `G` is an HNN extension of `B`, and `B` embeds in `G`.
  As `tz = zt`, `z` is central in `G`.

Let `K = f(H) = t H t^-1`, a subgroup of `H`. As `chi = 0` on `K`, `c` commutes with `K`.

## 2. Three mirrors

The method of this section is known: a gap from the angles between the fixed spaces of finite subgroups. See Dymara and Januszkiewicz (Invent. Math. 150, 2002), Ershov and Jaikin-Zapirin (Invent. Math. 179, 2010, arXiv:0809.4095) and Kassabov (Groups Geom. Dyn. 5, 2011, arXiv:0911.1983). The value
`1/sqrt(p)` for the group of order `p^3` is attributed to section 4.1 of Ershov and Jaikin-Zapirin in arXiv:2011.09276, Example 2.3. We know this from search results and have not compared the proofs. The proof here is complete in itself.

**Lemma.** Let `H` act by unitary operators on a Hilbert space. Let `P_i` be the average over `X_i`, that is, the projection to the vectors fixed by `X_i`, and `D = (1-P_1) + (1-P_2) + (1-P_3)`. Then `D` has no spectrum in the open interval from `0` to `1 - 2/sqrt5 > 0.1`. The kernel of `D` consists of the
vectors fixed by `H`.

*Proof.* Take two of the three groups, `X` and `Y`. By the commutator rule they generate a group of order 125, whose commutators commute with `X` and `Y` and form a group `Z` of order 5. Let `P, P'` be the projections for `X, Y`, and `Q = 1-P`, `Q' = 1-P'`. We show

    QQ' + Q'Q >= -(Q + Q')/sqrt5.        (1)

Split the space into the eigenspaces of `Z`. Where `Z` acts as `1`, `X` and `Y` commute, so `QQ' + Q'Q = 2QQ' >= 0`. On the other eigenspaces every `y != 1` in `Y` satisfies `y^-1 a y = w a` for a generator `a` of `X` and a number `w != 1`. So `y` carries vectors fixed by `a` to eigenvectors of `a` with
another eigenvalue, and `P y P = 0`. Averaging over `Y` gives **`P P' P = P/5`**, and in the same way `P' P P' = P'/5`. Let `R = P + P'`. Then `(R-1) P = P' P` and `(R-1)^2 P = P P' P = P/5`, and the same for `P'`. So the eigenvalues of `R` are `0` and `1 + 1/sqrt5`, `1 - 1/sqrt5` at most. Hence
`T = Q + Q' = 2 - R` is `>= 0` and `T - 1 >= -1/sqrt5`, and `QQ' + Q'Q = T^2 - T = T(T-1) >= -T/sqrt5`. This is (1).

Now add up (1) over the three pairs. Each `Q_i` occurs twice, and `Q_i^2 = Q_i`. So `D^2 >= D - (2/sqrt5) D`. If `Dv = 0`, then all `Q_i v = 0`, and `v` is fixed by `X_1, X_2, X_3`. QED

## 3. From the group to finite matrices

Suppose there are maps `g -> g^` from `G` to unitary `d x d` matrices (`d` may change along the sequence) with `||g^ k^ - (gk)^|| -> 0` for all `g, k`, and `z^` does not tend to `1`. Pass to a subsequence along which `||z^ - 1||` stays above some number `> 0`.

Let `Q` be the C*-algebra of bounded sequences of matrices modulo sequences that tend to `0`. Then `G` acts by unitary elements of `Q`, `z^5 = 1`, `z != 1`, and `z` commutes with `G`. So `z` has an eigenvalue `w != 1`, `w^5 = 1`, with a projection `p != 0` that is a polynomial in `z`. Lift `p` to a sequence of
projections `p_d`; infinitely many are not `0`, and we keep only those terms. As `p` commutes with `G`, `p_d g^ p_d` is almost unitary on the space of `p_d`. Replace it by its unitary polar part. *So we may assume that `z^ = w` is a number different from `1`, with `w^5 = 1`, on spaces of dimension `d >= 1`.*

Let `W = M_d` with `<u,v> = tau(u* v)`, a Hilbert space of finite dimension. Let `g` act on `W` by `g.v = g^ v g^*`. For unitary matrices `u, u'` the length of `u v u* - u' v u'*` is at most `2 ||u - u'||` times the length of `v`. So this action is again multiplicative up to errors that tend to `0` in the operator norm of `W`. So `G` acts by unitary
elements in the C*-algebra `Q_W` of bounded sequences of operators on the spaces `W`, modulo null sequences. `Q_W` embeds in the operators on a Hilbert space, so section 2 applies there.

## 4. The count

Let `D_d` be the self-adjoint operator on `W` made as in section 2 from the operators `g.` with `g` in `X_1, X_2, X_3` (take the self-adjoint part). Its class in `Q_W` is the `D` of section 2. So for late terms `D_d` has no spectrum near `[0.02, 0.08]`. Let `E_d` be its spectral projection for `(-1, 0.05)`. Its class `E` is the projection to
the kernel of `D`. Hence `g.E = E` for all `g` in `H`.

Let `E'_d = t. E_d (t.)^-1`, a projection of **the same rank**. Its class `E'` is the projection to the kernel of `t.D(t.)^-1`, the operator made in the same way from the groups `f(X_i)`. These lie in `H`, so this operator kills `E`, and `E'E = E`.

*So `EE' = E'` too.* At late terms `||(1-E'_d) E_d|| = r < 1`, so `|E'_d v|^2 >= (1-r^2) |v|^2` for `v` in the range of `E_d`. So `E'_d` maps the range of `E_d` injectively to the range of `E'_d`, hence onto, as both have the same finite dimension. A linear map between spaces of the same finite dimension and its adjoint have the same smallest singular
value. So also `|E_d v|^2 >= (1-r^2) |v|^2` for `v` in the range of `E'_d`, and `||(1-E_d) E'_d|| <= r`. As `r -> 0`, `EE' = E'`. *This is the only place where we use that matrices are finite.*

The matrix `c^` is a vector of length 1 in `W`. As `c` commutes with `K`, `g.c^ - c^ -> 0` for `g` in `K`. So `D'_d c^ -> 0`, where `D'_d = t.D_d(t.)^-1`, hence `E'_d c^ - c^ -> 0`, hence `E_d c^ - c^ -> 0`, hence `h.c^ - c^ -> 0` for all `h` in `H`. But for `h = e_31(x)` we have
`c h = h z c`, so `h c h^-1 = z^-1 c`, and `h.c^ - w^-1 c^ -> 0`. So `|1 - w^-1| = 0`. Contradiction. QED

## 5. Other norms

Let `|||.|||` be a norm on matrices with `|||u v u'||| = |||v|||` for unitary `u, u'` and `|||v||| >= ||v||`. If the maps are multiplicative up to errors tending to `0` in `|||.|||`, then also in `||.||`. So `z^ -> 1` in `||.||`. Then `|1 + y + y^2 + y^3 + y^4| >= 4` for all eigenvalues `y` of `z^` at late terms, so `|||z^ - 1||| <= |||(z^)^5 - 1|||/4 -> 0`. (Such a norm satisfies `|||v b||| <= |||v|||` if `||b|| <= 1`, as `b` is an average of unitary matrices.)
