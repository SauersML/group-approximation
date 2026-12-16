---
rg: 2
id: nonhyperlinear-by-copies-of-a-perfect-group-proof
kind: route
title: "Perfectness replaces involutions, and a list that no quiet list beats"
target: nonhyperlinear-by-copies-of-a-perfect-group
requires: []
---

The statement and the hypotheses (H0)-(H4) are those of the claim. The plan is that of the lamp group in `notes/short-proof/lamps.tex` of this repository, but nothing outside this page is needed except standard facts: von Neumann's minimax theorem, the spectral theorem, and tracial ultraproducts of matrix algebras.

## 1. Consequences of the hypotheses

1. `A_j <= P_j` commutes with `P_k` for `j != k`, by (H4).
2. For `k in N` the map `a -> a_(k) := a_oo a_k^-1` is a homomorphism `P -> A`:
   `a_oo b_oo b_k^-1 a_k^-1 = a_oo a_k^-1 b_oo b_k^-1` for `a, b in P`, as `b_(k)` commutes with `a_k`. Its image commutes with `P_k`, and `a_oo = a_k a_(k) = a_(k) a_k`.
3. Put `x_k = p_k x p_k^-1`. Then `z_k x_k = c x_k z_k`; and for `j != k`, `a_j` commutes with `x_k` (`a_j in A` commutes with `p_k` and with `x`).
4. `a sigma^e p_k^-1 = sigma^e p_k^-1 a_k` for all `a in A` and `e = 1, -1`. (Here (H1) is used: `sigma^-e a sigma^e = a_o` for both signs.)
5. *(Commutators.)* For every `s in A` there are finitely many `u_j, v_j, h_j in P` with `1 - s = sum_j (u_j - v_j)(1 - h_j)` in the group ring `Z[P]`.
   For a commutator put `w = g^-1 h^-1`: `1 - g h g^-1 h^-1 = (hg - gh) w = (1-h)(1-g) w - (1-g)(1-h) w`, and
   `(1-h)(1-g) w = (w - hw)(1 - w^-1 g w)`, similarly for the other term. For products use `1 - ab = (1-a) + a(1-b)`. By (H0) every `s in A` is a product of commutators of elements of `P`, so this gives all `s in A`.


## 2. Models and lists

For a `d x d` matrix `m` let `tau(m)` be the normalized trace, `<u,v> = tau(u* v)`, `|m|^2 = <m,m>`. A *model* of `G` is a sequence of maps `g -> g^` into unitary
`d x d` matrices (`d` may vary) with `|g^ h^ - (gh)^| -> 0` for all `g, h in G`. We may assume `1^ = 1` and `(g^-1)^ = (g^)*`. (If `g^2 = 1`, then `(g^)^2` is close to 1; replace each eigenvalue of `g^` by the nearer of `1, -1`.)

*If `G` is hyperlinear, it has a model with `|c^ - lambda| -> 0` for a complex number `lambda != 1` of absolute value one.* Let `G` be a subgroup of the unitary group
of a tracial ultraproduct `R` of matrix algebras. (It is enough to have a homomorphism from `G` to this unitary group that does not map `c` to 1; replace `G` and `c` by their images in the next lines.) As `c != 1`, the spectrum of `c` in `R` contains some `lambda != 1`. For small `delta > 0` the spectral projection `e` of `c` for the disc of radius `delta` around `lambda`
is not zero, and it commutes with `G`, as `c` does. So `g -> ge` is a homomorphism into the unitary group of `eRe`, again a tracial ultraproduct of matrix algebras, and `ce` is
within `delta` of `lambda e` in operator norm. Let `delta -> 0` and take a diagonal sequence.

*Fix such a model.* We derive a contradiction.

**Lists.** A *list* is a finite family `Z = (m_1,...,m_r)` of `d x d` matrices; `|Z|^2 = sum |m_i|^2`, and `<Z,Z'> = sum <m_i,m'_i>` for lists of equal length (add zeros if necessary). It is *full* if `sum m_i m_i* = sum m_i* m_i = 1`,
and *bounded* if both sums are `<= 1`. Parts of full lists are bounded; one unitary matrix is a full list. The *product* `YZ` consists of all `yz`. The *mixture* of lists with given probabilities puts them one after another, each multiplied by the root of its
probability. (These and the other elementary facts of this section are quick to check.) Products and mixtures of full (bounded) lists are full (bounded), and so are averages, member by member, of bounded lists of equal length (bounded). If `Y` is bounded, then `|YZ| <= |Z|` and `|ZY| <= |Z|`; so in a product of bounded lists the errors of the
factors add up.

*Rotations.* To *rotate* `Z` is to replace it by the list of all `sum_k u_ik m_k`, with `(u_ik)` a unitary scalar matrix; zeros may be added before and left out after. This changes neither `|Z|` nor the two sums. Let `C_Z(u) = sum_k m_k <m_k,u>`, a positive
self-adjoint operator on the space of matrices, with trace `|Z|^2`. Two lists are rotations of each other exactly if they have the same `C_Z`; so a list up to rotation *is* the operator `C_Z`, and mixtures are convex combinations of these operators. By the spectral theorem every list can be rotated so that
its non-zero members are perpendicular; they are then called *pieces*, and they are unique up to rotations among pieces of equal size `|v|^2`. Call `Z` *symmetric* if `Z* = (m_k*)` is a rotation of `Z`; then `C_Z` commutes with `*`, and the pieces can be chosen self-adjoint. For a full symmetric list with
self-adjoint pieces `v_h`: `sum v_h^2 = 1`.

*Moves.* For `g in G` let `gZ` be the list of all `g^ m (g^)*`. For unitary `u,w` and bounded `Z` we have `|uZu* - wZw*| <= 2|u-w|`, however long `Z` is. So

> (R) an identity between finite linear combinations of elements of `G` may be applied to bounded lists, up to `o(1)`.

Here and below `o(1)` tends to 0 along the model; it may depend on finitely many elements of `G` and on constants chosen before, but never on the list.

*Energy.* Let `S` be a finite symmetric generating set of `A`; `E(Z)^2 = sum_(s in S) |sZ - Z|^2`, and `E_i(Z)^2 = sum_(s in S) |s_i Z - Z|^2` for `i in N`. A rotation does not change them, and `E(Z)^2` is a linear function of `C_Z`. If `a in A` is a word of length `l` in `S`, then
`|aZ - Z| <= l E(Z) + o(1)` for bounded `Z`. Note `E(Z) <= 2 sqrt|S|`.


## 3. Copies are free

**Lemma 1.** There is a number `K` such that for every finite set `F` of rooms there are averages `Lambda_i` (`i in F`) of finitely many elements of `A` with

    sum_(i in F) E_i(Lambda_i Z)^2 <= K E(Z)^2 + o(1)      for all bounded lists Z.

*Proof.* Let `l` be such that each `s_oo`, `s in S`, is a word of length at most `l` in `S`, and `K = (l^2+1)|S|`. Fix `F`. For each `s in S` fix an identity as in 1.5, and let `U` be the finite subset of `P` of all `u_j, v_j` that occur.
For `i in F` let `O_i` be the set of all `u_k` (`k in F`, `k != i`) and all `u_(i)`, `u in U`, together with their inverses: a finite symmetric subset of `A` that commutes with `P_i`, by (H4) and 1.2.
Each `r in O_i` acts on lists of a given length as a unitary map, by conjugation with its own matrix `r^`, and `r^-1` acts as its inverse. Let `M_i` be the average of `(1+r)/2`, `r in O_i`; it is self-adjoint with eigenvalues in `[0,1]`.
Let `Lambda_i = M_i^q`; the number `q` is chosen at the end of the proof, before the term of the model.

*Forgetting.* For a list `v` and `r in O_i` we have `|(1-r)v|^2 = 2 Re<v,(1-r)v>`. So `<v,(1-M_i)v>` is the average over `r in O_i` of `|(1-r)v|^2/4`, and `|(1-r)v|^2 <= 4|O_i| <v,(1-M_i)v>`. Put `Lambda_i v` for `v`:
`|(1-r) Lambda_i v|^2 <= 4|O_i| <v, M_i^(2q)(1-M_i) v> <= (2|O_i|/q)|v|^2`, since `2q t^(2q)(1-t) <= 1` on `[0,1]`. Let `kappa = sqrt(2 max|O_i| / q)`. Taking adjoints, `|Lambda_i (1-r) v| <= kappa |v|` for `r in O_i`, so
`|Lambda_i (u' - v') w| <= 2 kappa |w|` for `u', v' in O_i` and all `w`. Now let `s in S`, and let `s'` be `s_k` with `k in F`, `k != i`, or `s_(i)`. Since `b -> b_k` and `b -> b_(i)` are homomorphisms `P -> A`,
`1 - s' = sum_j (u'_j - v'_j)(1 - h'_j)` with `u'_j, v'_j in O_i` and `h'_j in A`. So for bounded `w`

    (*)   |Lambda_i (1-s') w| <= 2 kappa sum_j |(1-h'_j) w| + o(1).

*Pythagoras.* `C` stands for constants that may depend on `F`, but neither on `q` nor on `Z` or the model. Fix `s in S`; put `u = (1-s_oo) Z`, `y_i = (1-s_i) Lambda_i Z`. As `O_i` commutes with `A_i`, `y_i = Lambda_i (1-s_i) Z + o(1)`. So `|y_i| <= C E(Z) + o(1)`, and `|u| <= l E(Z) + o(1)`.

- `|y_i - Lambda_i u| <= C kappa E(Z) + o(1)`: since `s_oo = s_i s_(i)`, we have `1 - s_oo = (1-s_i) + s_i (1-s_(i))`; `s_i` commutes with `Lambda_i` up to `o(1)`; and by (*) `|Lambda_i (1-s_(i)) Z| <= 2 kappa sum_j |(1-(h_j)_(i)) Z| + o(1) <= C kappa E(Z) + o(1)`, since `(h_j)_(i) in A` is a word in `S`.
- `|Lambda_k y_i| <= C kappa E(Z) + o(1)` for `k != i` in `F`: apply (*) in room `k` with `s' = s_i`, `w = Lambda_i Z`, and note `(1-(h_j)_i) Lambda_i Z = Lambda_i (1-(h_j)_i) Z + o(1)`, since `O_i` commutes with `(h_j)_i in P_i`; and `(h_j)_i in A` is a word in `S`.

Hence, up to errors of size `C kappa E(Z)^2 + o(1)`: for `i != k`, `<y_i,y_k> ~ <y_i, Lambda_k u> = <Lambda_k y_i, u> ~ 0`; and `Re<y_i,u> ~ <Lambda_i u, u> >= |Lambda_i u|^2 ~ |y_i|^2`. So

    0 <= |u - sum_i y_i|^2 <= |u|^2 - sum_i |y_i|^2 + C kappa E(Z)^2 + o(1).

Choose `q` with `C kappa <= 1`. Then `sum_i |y_i|^2 <= (l^2+1) E(Z)^2 + o(1)`. Add up over `s in S`. QED

**Lemma 2 (filling up).** Let `0 < eta <= 1/4`, `Z` a bounded symmetric list, `M = sum zz* = sum z*z`. Let `Z^+` be `sqrt(1-eta) Z` together with the matrix `y = sqrt(1-(1-eta)M)`. It is full and symmetric. (i) If a unitary matrix moves `Z` by `nu` (that is, `|gZg* - Z| = nu`), it moves `Z^+` by at most `nu/sqrt(eta)`.
(ii) If `|Z - X| <= eta` for a full list `X`, then `|Z^+ - X| <= 2 sqrt(eta)`.

*Proof.* `y = y*` and `y^2 = 1-(1-eta)M`, so `Z^+` is full; it is symmetric since `Z` is. (i) Let the matrix carry `z` to `z'`, `M` to `M'`, `y` to `y'`; put `m = y'-y`. The eigenvalues of `y, y'` are at least `sqrt(eta)`, and `y'^2 - y^2 = y'm + my`. So
`2 sqrt(eta) |m|^2 <= tau(m y' m) + tau(m m y) = <m, y'^2-y^2> = -(1-eta) <m, M'-M>`. Now `M'-M = sum (z'-z) z'* + sum z (z'-z)*`, and `sum |mz'|^2 <= |m|^2`, `sum |mz|^2 <= |m|^2`. So `|<m,M'-M>| <= 2 nu |m|`, and `|m| <= (1-eta) nu/sqrt(eta)`. The square of the movement of `Z^+` is at most `(1-eta) nu^2 + (1-eta)^2 nu^2/eta = (1-eta) nu^2/eta`.
(ii) `|Z|^2 >= (1-eta)^2 >= 1-2eta`, so `|y|^2 = 1-(1-eta)|Z|^2 <= 3 eta`; and `sqrt(1-eta) Z` is within `2 eta` of `X`. The squares add up to at most `3 eta + 4 eta^2 <= 4 eta`. QED


## 4. The score

Let `X` be a full symmetric list with pieces `v_h` of size `a_h`. For any list `Z`, rotated so that its members `u_i != 0` are perpendicular, of size `a'_i = |u_i|^2`, let

    m_X(Z) = sum_(i,h)  a_h/(a_h + a'_i) |u_i v_h|^2 .

If `Z` is full, the weights `|u_i v_h|^2` add up to 1. *The same number is*

    (G)   min over B of  sum_h ( sum_(u in Z) |B_h(u) - u v_h|^2 + a_h |B_h|^2 ),

where the `B_h` are linear maps of the space of matrices to itself and `|B_h|^2` is the sum of the squares of all matrix entries of `B_h` (in an orthonormal basis for `<,>`). Indeed (G) does not change if `Z` is rotated, so take `Z = (u_i)`; then `B_h = 0` on everything perpendicular to all `u_i`, and the value `b = B_h(u_i)` costs `|b - u_i v_h|^2 + (a_h/a'_i)|b|^2`, whose minimum is `a_h/(a_h+a'_i) |u_i v_h|^2`. So `m_X(Z)` depends only on `C_Z` and `C_X`.

- (a) `m_(wXw*)(wZw*) = m_X(Z)` for unitary `w`.
- (b) If `Z` is full and symmetric too, `m_X(Z) + m_Z(X) = 1`: with self-adjoint pieces, `|u_i v_h| = |(u_i v_h)*| = |v_h u_i|`.
- (c) For fixed `B` the cost in (G) of a mixture in the place of `Z` is the average cost; so `m_X(Z)` is concave in `Z` (that is, in `C_Z`). By (b) it is convex in `X`, if `Z` is full and symmetric.
- (d) `|m_X(Z) - m_X(Z')| <= 2 rho |Z - Z'|` if `|Z|, |Z'| <= rho`.
- (e) For each `h` let `Z_h` be a part of `Z`, and let `kappa` be such that `sum_(u in Z_h) |<u,r>|^2 <= kappa a_h |r|^2` for all `h` and all matrices `r`. Then `m_X(Z) >= (1+kappa)^-1 sum_h sum_(u in Z_h) |u v_h|^2`.

*Proof of (d).* Let `Z` move along the segment with constant velocity `Z.`; then `|Z| <= rho` all the time. Let `V_h(u) = u v_h`, `F` the best rules for `Z`, `D_h = V_h - F_h`, `Theta = sum_h D_h* D_h`. We have `F_h = V_h C_Z (C_Z + a_h)^-1`, a smooth function of time; as `F` is best, its change does not matter to first order. So the speed of the score is
`|2 Re sum_h <D_h Z, D_h Z.>| = |2 Re <Theta Z, Z.>|`, and it is enough to show `|Theta Z| <= rho`. As `F` is best, `sum_h <D_h Z, B_h Z> = sum_h a_h <F_h, B_h>` for all `B`. For `B_h = F_h Theta` the right side is `sum_h a_h trace(F_h* F_h Theta) >= 0`. So
`|Theta Z|^2 = sum_h <D_h Z, D_h Theta Z> <= Re sum_h <D_h Z, V_h Theta Z> <= (sum_h |D_h Z|^2)^(1/2) |Theta Z|`, since `sum_h |V_h Z'|^2 = |Z'|^2` for every list `Z'`; and `sum_h |D_h Z|^2` is at most the cost of `F`, so at most the cost of `B = 0`, which is `|Z|^2 <= rho^2`.
*Proof of (e).* In (G) each `h` can be treated alone, and the cost for `h` can only drop if we keep only the members in `Z_h`. Rotate `Z_h` so that its non-zero members are perpendicular; the two sums do not change. The condition for `r = u` gives `|u|^2 <= kappa a_h`; so each share `a_h/(a_h+|u|^2)` is at least `1/(1+kappa)`. QED

**Lemma 3 (four pieces in a row).** Let `v_h` be the self-adjoint pieces of a full symmetric list, of size `a_h`. The numbers `|v_l v_j v_i v_h|^2` add up to 1. Call a row `(l,j,i,h)` *bad* if `a_h < a_l`, `a_h < a_j` and `a_h < a_i`, otherwise *good*. The good rows have total weight at least `5/8`.

*Proof.* `sum_l |v_l r|^2 = sum_l |r v_l|^2 = |r|^2` for every matrix `r`. So the weights add up to 1, and the pair `(i,h)` has weight `|v_i v_h|^2`. A row and its reverse `(h,i,j,l)` have the same weight. As `(i,h)` and `(h,i)` have the same weight, `a_i <= a_h` has weight at least `1/2`; that is, `tau(P) >= 1/2` for
`P = sum_(a_i <= a_h) v_i v_h^2 v_i`. Since `|v_l v_j v_i v_h|^2 = tau(v_j v_l^2 v_j . v_i v_h^2 v_i)`, the rows with `a_i <= a_h` and `a_j <= a_l` have weight `tau(P^2) >= tau(P)^2 >= 1/4`. Such a row and its reverse are both good. A row and its reverse are never both bad. So the bad rows have weight at most `(1 - 1/4)/2 = 3/8`. QED


## 5. Hidden switches are noticed

**Proposition.** Let `Y` be a full symmetric list, `lambda != 1` with `|lambda| = 1`, `x_1..x_r` ("switches") and `w_1..w_r` ("checks") unitary matrices such that for all `alpha` and all `beta != alpha`

    |w_a Y w_a* - Y| <= eps,    |w_a x_a w_a* - lambda x_a| <= eps,    |w_a x_b w_a* - x_b| <= eps        (a = alpha, b = beta).

Let `Q` be the mixture of the `2r` matrices `x_a, x_a*` with equal probabilities, and `H = YYYQYYY`. Put `kappa = 12/(r |1-lambda|^2)` and `delta = 7 r eps/|1-lambda|`. If `delta <= 1`, then `m_Y(H) >= 5/8 - kappa - 7 delta`.

*Proof.* We may take `Y = (v_h)`, self-adjoint pieces. Let `W_a` be the unitary map `f -> w_a f w_a*` of the space of matrices, `P_a = (1+W_a)/2` and `P'_a = 1 - P_a = (1-W_a)/2`. *By the parallelogram identity `|P_a f|^2 + |P'_a f|^2 = |f|^2` for every matrix `f`.*

The members of `H` are `u = (2r)^(-1/2) y x' v_l v_j v_i` with `y in YYY` and `x' = x_b` or `x_b*`. Taking adjoints, the assumptions hold for `x_a*` with the conjugate of `lambda`. So, for `x' = x_b` or `x_b*`, the list `L = YYYx'YYY` is moved by `W_a` by at most `7 eps` if `a < b`, and `W_b L` is within `7 eps` of `mu L`, `mu = lambda` or its conjugate. The same holds for `W_a^-1`, with the conjugate of `mu`.
Hence `|P_a* L - L| <= 7 eps/2` for `a < b`, and `|P'_b* L - nu L| <= 7 eps/2` with `nu = (1 - conj(mu))/2`, `|nu| = |1-lambda|/2`. Replace each member `u` of `H` by

    u' = nu^-1 P_1* ... P_(b-1)* P'_b* u .

As `P_a*` makes nothing longer, the new list `H'` satisfies `|H - H'| <= |nu|^-1 r (7 eps/2) = delta`. So `|H'| <= 1 + delta <= 2`.

For each `h` let `H'_h` be the part of `H'` for which the row `(l,j,i,h)` is good. *For every matrix `q`:*

    (F)   sum_(u' in H'_h) |<u',q>|^2 <= kappa a_h |q|^2 .

Indeed `|<u',q>| = |nu|^-1 |<u,q_b>|` with `q_b = P'_b P_(b-1) ... P_1 q`, and by the parallelogram identity `sum_b |q_b|^2 <= |q|^2`. Fix `b`, `x'` and `y`, and put `t = x'* y* q_b`. Then
`<y x' v_l v_j v_i, q_b> = <v_l v_j v_i, t> = <v_i, v_j v_l t> = <v_j, v_l t v_i> = <v_l, t v_i v_j>`, and the `v_i/sqrt(a_i)` are orthonormal. So the products with `a_i <= a_h` contribute at most `sum_(l,j) a_h |v_j v_l t|^2 = a_h |t|^2`, and those with `a_j <= a_h`, or with `a_l <= a_h`, no more. In a good row one of the three holds. As `sum_y |x'* y* q_b|^2 = |q_b|^2`, the sum in (F) is at most
`|nu|^-2 (2r)^-1 sum_b 2 . 3 a_h |q_b|^2 <= 3 a_h |q|^2/(r |nu|^2) = kappa a_h |q|^2`.

By (d) with `rho = 2`, (e), (F) and Lemma 3: `m_Y(H) >= m_Y(H') - 4 delta >= (1+kappa)^-1 sum_h sum_(u' in H'_h) |u' v_h|^2 - 4 delta`. If we put `u` for `u'` in the double sum, it changes by at most `|H-H'| (|H|+|H'|) <= 3 delta`, since `sum_h |f v_h|^2 = |f|^2`; and then it is the weight of the good rows, since `sum_y |y f|^2 = |f|^2`. So
`m_Y(H) >= (1+kappa)^-1 5/8 - 7 delta >= 5/8 - kappa - 7 delta`. QED


## 6. The end

**The choices**, in this order (`r` is now the number of switches): `eta = 10^-6`; `r` with `12/(r|1-lambda|^2) <= 1/100`; `n >= 100 K/eta`; different rooms, called `1,...,n+r`; `F = {1,...,n}` and the averages `Lambda_i`, `i in F`, of Lemma 1. Let `C` be such that the checks `z_j`, `n < j <= n+r`, are words of length at most `C` in `S`, and each `Lambda_i` is an average of such words.
Let `eps <= eta` be so small that `7 r eps/|1-lambda| <= 1/1000`, and `theta > 0` with `C sqrt(theta) = eps/2`. All that follows is said at late terms of the model.

Call a list *quiet* if it is full and symmetric and `E(X)^2 <= theta`. The checks and the `Lambda_i` move a quiet list by at most `C sqrt(theta) + o(1) <= eps`.

**Lemma 4 (nobody wins on one side).** At each term, for one of the two signs `e = 1, -1` (it may depend on the term), there is a quiet list `X` with `m_X(sigma^e Z) <= 1/2` for all quiet lists `Z`.

*Proof.* The quiet lists, up to rotation, form a convex compact set `QQ` in a space of finite dimension: they are the positive operators `T` with `T(u*) = T(u)*`, for which the two linear conditions "full" and the linear condition `E^2 <= theta` hold; the trace is 1; and the list `(1)` is quiet. (The sum `sum m_k m_k*` is linear in `C_X`, since each entry of `m m*` has the form `<m,Lm>` with a linear map `L`, and `sum_k <m_k,L m_k> = trace(L C_X)`.) *Here we use that the matrices have finite size.*
Let `f(X,Z) = m_X(sigma Z) - 1/2` on `QQ x QQ`. By (c) it is concave in `Z` and convex in `X`. It is continuous: the matrices `sqrt(T)(e_i)`, for a fixed orthonormal basis `e_i`, form a list that belongs to `T` and depends continuously on it; use (d), and (b) for `X`. By von Neumann's minimax theorem `min_X max_Z f = max_Z min_X f =: v`.
If `v <= 0`, there is a quiet `X` with `f(X,Z) <= 0` for all quiet `Z`: this is the claim for `e = 1`. If `v >= 0`, there is a quiet `Z_0` with `m_X(sigma Z_0) >= 1/2` for all quiet `X`. By (a) and (b), `m_(Z_0)(sigma^-1 X) = m_(sigma Z_0)(X) = 1 - m_X(sigma Z_0) <= 1/2` for all quiet `X`: this is the claim for `e = -1`. QED

**The view.** Take `e` and `X` from Lemma 4. For `i in F` let `X_i = (Lambda_i X)^+`, and `Y_i` the mixture of all `p_j X_i`, `j in F`, `j != i`, with equal probabilities. Let `Q` be the mixture of the `x_j^`, `(x_j^)*`, `n < j <= n+r`, and `H(Y) = YYYQYYY`. Let

    V_i = sigma^-e p_i^-1 H(Y_i),        V = the mixture of V_1,...,V_n with equal probabilities.

All these lists are full and symmetric.

*`V` is quiet.* Let `s in S`. By 1.4, `s sigma^-e p_i^-1 = sigma^-e p_i^-1 s_i`. And `s_i` commutes with `p_j` and `x_j` for `j != i`. So with Lemma 2 (i) `|sV_i - V_i| <= 6 |s_i X_i - X_i| + o(1) <= (6/sqrt(eta)) |s_i Lambda_i X - Lambda_i X| + o(1)`. Square, add up over `s in S`, and use Lemma 1:
`E(V)^2 = av_i E(V_i)^2 <= (36/(eta n)) sum_i E_i(Lambda_i X)^2 + o(1) <= (36K/(eta n)) theta + o(1) <= theta`. Hence `m_X(sigma^e V) <= 1/2`.

*`V` is fine.* Let `Y` be the mixture of `p_1 X,...,p_n X` with equal probabilities, and `H = H(Y)`. By Lemma 2 (ii) `X_i` is within `2 sqrt(eta)` of `X`. If we replace `p_i X` in `Y` by zeros and multiply the rest by `sqrt(n/(n-1))`, then `Y` changes by `(2 - 2 sqrt(1-1/n))^(1/2) <= sqrt(2/n) <= sqrt(eta)` (note `K >= 1`). So `Y_i` is within `3 sqrt(eta) = 3/1000` of `Y`, and `H(Y_i)` within `18/1000 < 1/50` of `H`.
The proposition applies to `Y`, the switches `x_j^` and the checks `z_j^`, `n < j <= n+r`: `z_j in A` commutes with `p_i` for `i in F`, so it moves `Y` by at most `eps`, as it moves `X` by at most `C sqrt(theta) + o(1)`; and `z_j x_j = c x_j z_j`, `c^ -> lambda`, and `z_j x_k = x_k z_j` for `k != j`. So `m_Y(H) >= 5/8 - 1/100 - 7/1000 > 3/5`.

*Together*, as `sigma^e V_i = p_i^-1 H(Y_i) + o(1)`:

    1/2 >= m_X(sigma^e V) >= av_i m_X(p_i^-1 H(Y_i)) - o(1)      by (c) and (d),
         = av_i m_(p_i X)(H(Y_i)) - o(1)                          by (a),
        >= av_i m_(p_i X)(H) - 1/25 - o(1)                        by (d) with rho = 1,
        >= m_Y(H) - 1/25 - o(1)                                   by (c), as Y is the mixture of the p_i X,
         > 3/5 - 1/25 - o(1)  >  1/2 .

This contradiction proves the theorem. QED

*Sources.* Lists, the score, "copies are free" and "hidden switches are noticed" are from the lamp paper; the unbeaten list and the product `YYYQYYY` are from its next version. The two-sided minimax lemma, by which `sigma^2` only has to commute with `A`, was suggested by the agent of the project that formalizes the lamp paper.
