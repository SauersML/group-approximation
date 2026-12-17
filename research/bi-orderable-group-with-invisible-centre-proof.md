---
rg: 2
id: bi-orderable-group-with-invisible-centre-proof
kind: route
title: "A normal subgroup outside the centre contains transvections along every vector, with coefficients in an ideal; a unit 1 - k l^2 < 0 then turns the plane once around"
target: bi-orderable-group-with-invisible-centre
requires: []
---

Notation as in `bi-orderable-group-with-invisible-centre`. `I = sR` is the ideal of all elements of `R` that become 0 for `s = 0`. `k` is the fraction field of `R`. `G~` is the universal cover of `G = Sp(2g,`**R**`)`. `[g,h] = g h g^-1 h^-1`. "Ideal" means ideal of `R`.

## 1. The order

A polynomial with constant term 1 is invertible in the ring `Z[[s]]` of formal power series. So `R` embeds in `Z[[s]]`, the intersection of all `s^i R` is 0, and `R/s^i R = Z[s]/(s^i)`. Let `Q_i` be the group of all `X in Q` that are 1 modulo `s^i`. Then `Q = Q_1`, the intersection of all `Q_i` is 1, `[Q,Q_i] <= Q_(i+1)`, and `Q_i/Q_(i+1)` embeds in the additive group of integer `2g x 2g` matrices by `1 + s^i A -> A` modulo `s`. So all `Q/Q_i` are torsion-free nilpotent. An element `1 != X in Q_i - Q_(i+1)` is called positive if the image of `X` in `Q_i/Q_(i+1)` is positive, for a fixed order of this free abelian group. As conjugation with `Q` is trivial on `Q_i/Q_(i+1)`, this is a bi-order of `Q`. And `Q` is residually finite, since the homomorphisms `R -> (Z/n)[s]/(s^i)` separate the elements of `R`.

`E` is a central extension of `Q` by `<z>`. Call an element of `E` positive if its image in `Q` is positive, or if it is `z^j` with `j > 0`. This is a bi-order of `E`.

## 2. Transvections

Let `V = R^(2g)` with the standard symplectic form `( , )` and the basis `e_1,...,e_g,f_1,...,f_g`, `(e_i,f_i) = 1`. For a real vector `u` let `N_u(v) = (v,u)u`. For real vectors `a, b` with `(a,b) = 0` let `A_(a,b)(v) = (v,a)b + (v,b)a`. For real `r` let

    T(u,r) = 1 + r N_u,        S(a,b,r) = 1 + r A_(a,b).

They lie in `G`: `S(a,b,r) = T(a+b,r) T(a,-r) T(b,-r)`, because `N_u N_(u')= 0` if `(u,u') = 0`. If `r in I` and `u, a, b in V`, they lie in `Q`. For `X in G`

    X T(u,r) X^-1 = T(Xu,r),   X S(a,b,r) X^-1 = S(Xa,Xb,r).        (1)

Let `(a,b) = (a,b') = 0`. Then `A_(a,b) A_(a,b') = (b',b) N_a`, and `A_(a,b) N_a = N_a A_(a,b) = 0`. So

    S(a,b,r) S(a,b',r') = S(a, rb + r'b', 1) T(a, r r' (b',b)),      (2)
    [S(a,b,r), S(a,b',r')] = T(a, 2 r r' (b',b)),                    (3)

`S(a,b,r)^-1 = S(a,-b,r)`, and `T(a,r)` commutes with all `S(a,b,r')`.

*Lifts.* Let `T~(u,r)` and `S~(a,b,r)` in `G~` be the end points of the lifts of the paths `t -> T(u,tr)` and `t -> S(a,b,tr)`, `0 <= t <= 1`, that begin with 1. For `r in I` and `u, a, b in V` they lie in `E`. By uniqueness of lifts, (1) holds for the lifts, with any `X~ in G~` over `X`. For fixed `a != 0` the elements `S(a,b,1)T(a,r)` with `(a,b) = 0` form a Heisenberg group of dimension `2g - 1`. (`b` and `r` are not unique, since `S(a,a,r) = T(a,2r)`.) It is homeomorphic to a real vector space, so simply connected, and it lifts isomorphically. So (2) and (3) hold for the lifts too.

## 3. A normal subgroup of Q contains a transvection

**Lemma 1.** Let `1 != N'` be a normal subgroup of `Q`. Then `N'` contains some `T(a,t)` with `0 != a in V`, `0 != t in k`.

*Proof.* Let `1 != X in N'`. If `Xu` were a multiple of `u` for all `u in V`, `X` would be a scalar `c` with `c^2 = 1`, and `c = 1`, as `X` becomes 1 for `s = 0`. So there is `u in V` such that `u` and `p = Xu` are linearly independent. `N'` contains `Y = [X,T(u,s)] = T(p,s) T(u,-s)`.

*A plane.* There are a plane `P` in `k^(2g)` on which the form is not degenerate, and `1 != Y_2 in N'` that maps `P` to itself and is the identity on the orthogonal complement of `P`. If `(u,p) != 0`, take the span of `u, p` and `Y_2 = Y`. If `(u,p) = 0`, there is `w in V` with `(w,u) = 0` and `c = (w,p) != 0`. Then `Yw = w + scp`. Take the span of `w, p` and `Y_2 = [Y,T(w,s)] = T(w + scp,s) T(w,-s)`. In both cases `Y_2 != 1`, because `T(u,s) = T(u',s)` only for `u' = +-u`.

*Case 1: `Y_2 - 1` is not invertible on `P`.* `Y_2` has determinant 1 on `P`, so it is unipotent there, and `Y_2 = T(a,t)` with `a in P`; multiply `a` by a denominator, so that `a in V`.

*Case 2: `Y_2 - 1` is invertible on `P`.* As `2g >= 4`, there is `0 != a in V` orthogonal to `P`. For `b in P`, `b in V`, `N'` contains, by (1) and (2),

    [Y_2, S(a,b,s)] = S(a,Y_2 b,s) S(a,-b,s) = S(a, s b', 1) T(a,*),   b' = Y_2 b - b.

Take this for two linearly independent `b_1, b_2`. By (3) the commutator of the two elements is `T(a,2 s^2 (b_2',b_1'))`, and `(b_2',b_1') != 0`. QED

**Lemma 2.** Let `N` be a normal subgroup of `E`, not contained in `<z>`. For every `0 != c in V` there is an ideal `J_c != 0` in `I` with `T~(c,l) in N` for all `l in J_c`.

*Proof.* By Lemma 1, applied to the image of `N` in `Q`, `N` contains some `T~(a,t) z^j`, `a in V`, `t in k`, both not 0. (`T~(a,t)` lies in `E`, also if `t` is not in `I`, because it lies over an element of `Q`.)

First let `c` be orthogonal to `a` and linearly independent of `a`. There is `b in V` with `(b,c) = 0` and `d = (b,a) != 0`; after multiplying `b` by an element of `R` we may assume that `4td^2 in R`. For `r in I` the element `S~(c,b,r)` lies in `E`, and `z` is central. `T(a,t)` maps `c` to `c` and `b` to `b + tda`. So `N` contains

    [T~(a,t) z^j, S~(c,b,r)] = S~(c, b + tda, r) S~(c,-b,r) = S~(c, rtda, 1) T~(c, -r^2 t d^2),

since `(-b, b + tda) = -td^2`. Multiply this by the same element for `-r`. So `T~(c,-2r^2 t d^2) in N` for all `r in I`. Because of `(r+r')^2 - r^2 - r'^2 = 2rr'` and `T~(c,l)T~(c,l') = T~(c,l+l')`, it follows that `T~(c,l) in N` for all `l` in the ideal `4td^2 I^2`, which is not 0.

In the other cases there is `0 != c' in V` that is orthogonal to `a` and to `c` and linearly independent of each of them: if `c` is a multiple of `a`, take any vector orthogonal to `a` that is not a multiple of `a`; if not, then `(a,c) != 0`, and any `c' != 0` orthogonal to both will do. Go from `a` to `c'` and from `c'` to `c`. QED

## 4. Once around

Let `N` be a normal subgroup of `E`, not contained in `<z>`. We show that `z in N`. By Lemma 2 there is an ideal `J != 0` in `I` (the product of four ideals) such that

    T~(c,l) in N   for all l in J and c = e_1, f_1, e_1 + f_1, e_1 - f_1.      (4)

Note that `T~(-c,l) = T~(c,l)`. Let `0 != l in J`. For a positive integer `m` put `v = 1 - m l^2`. Write `l = p(s)/q(s)` with `p(0) = 0`, `q(0) = 1`. Then `v = (q^2 - m p^2)/q^2`, and numerator and denominator are 1 for `s = 0`. So `v` is a unit of `R`. Choose `m` so large that the real number `v` is negative. The elements `v - 1` and `1 - v^-1 = (v-1)/v` lie in `J`.

In the plane with the basis `e_1, f_1` let `x(r) = T~(e_1,-r)` and `y(r) = T~(f_1,r)`. They lie over the matrices

    ( 1  r )        ( 1  0 )
    ( 0  1 )        ( r  1 ).

For real `b != 0` let `w(b) = x(b) y(-b^-1) x(b)`. It lies over the matrix with the rows `(0, b)`, `(-b^-1, 0)`. Let `D = w(v) w(1)^-1`.

**D lies in N.** Let `n_1 = x(v-1)` and `n_2 = y(1 - v^-1)`, elements of `N`. Then `w(v) = x(1)n_1 y(-1)n_2 x(1)n_1`, and so

    D = n_1 * [x(1) n_2 x(1)^-1] * [w(1) n_1 w(1)^-1].

(`x(1)` commutes with `n_1`, and `y(-1)` with `n_2`.) By (1) the second factor is `T~(e_1 + f_1, 1 - v^-1)`, and the third one is `T~(f_1, 1-v)`, since `w(1)` maps `e_1` to `-f_1`. By (4) all three lie in `N`.

**D' = w(1)^-1 D w(1) lies in N.** `w(1)^-1` maps `e_1` to `f_1` and `f_1` to `-e_1`. So conjugation with `w(1)^-1` turns the three factors into transvections along `f_1`, `e_1 - f_1` and `e_1` with coefficients in `J`. By (4) they lie in `N`.

**D D' = w(1)^-4.** For `b != 0` let `D(b) = w(b) w(1)^-1`, over the diagonal matrix with the entries `b, b^-1`. For `b > 0` put `delta(b) = D(b)`. As `D(1) = 1`, this is the lift of the group of positive diagonal matrices to a one-parameter group. As `w(-1) = w(1)^-1`, `D(-1) = w(1)^-2`. For `b < 0` the two continuous functions `D(b)` and `delta(|b|) w(1)^-2` lie over the same matrices and agree at `b = -1`; so they are equal. Conjugation with `w(1)^-1` maps `delta(b)` to `delta(b)^-1`, first for the matrices and then, by continuity, in `G~`. So `w(1)^2` commutes with `delta(b)`. With `delta = delta(|v|)`

    D D' = delta w(1)^-2 * delta^-1 w(1)^-2 = w(1)^-4.

**w(1)^4 generates the kernel of `G~ -> G`.** `w(1)` is the end point of the lift of the path `t -> x(t)y(-t)x(t)`, `0 <= t <= 1`. This path moves the vector `e_1` along `(1 - t^2, -t)`, that is, from `(1,0)` to `(0,-1)` inside one quadrant, by a quarter turn. The matrix below `w(1)` is a rotation by a quarter turn in the same direction. So the loop that belongs to `w(1)^4` moves `e_1` exactly once around 0. The map from `pi_1(SL(2,`**R**`))` to `pi_1` of the plane without 0 is an isomorphism, and `SL(2,`**R**`) -> Sp(2g,`**R**`)` induces an isomorphism of fundamental groups (compare the maximal compact subgroups `U(1) -> U(g)` and the determinant). So `w(1)^4 = z` or `z^-1`.

Hence `z in N`. QED

## 5. The consequences

(a) `T(e_1,s)` and `T(f_1,s)` generate a free group: put `s = 2` in the polynomial matrices and use Sanov's theorem. So `Q` is not amenable. If `z` is not trivial in an amenable quotient `E/N`, then `N <= <z>` by the theorem, and `Q` is a quotient of `E/N`, a contradiction.

(b) Let `f: Q -> Q/M`, `M != 1`, and suppose that the class of `E` is `f^*` of the class of an extension `E_1` of `Q/M` by `Z`. Then there is a homomorphism `E -> E_1` over `f` that is the identity on `Z`. Its kernel meets `<z>` in 1 and maps isomorphically to `M`. This contradicts the theorem.

(c) Soficity and hyperlinearity are properties of finite subsets, and subgroups of bi-orderable groups are bi-orderable.
