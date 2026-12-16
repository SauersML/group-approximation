---
rg: 2
id: how-many-orders-can-be-told-apart-proof
kind: route
title: "Plante's affine actions turn sign patterns of orders into sign patterns of linear forms; free abelian factors of rank at least 2 give the lower bounds"
target: how-many-orders-can-be-told-apart
requires: []
---

Notation as in the claim. `P` is the set of positive elements of a left order. The *sign pattern* of an order on a set `F` of elements `!= 1` tells for each `g` in `F` whether `g` or `g^-1` is positive. If `P` is a left order, so is `P^-1` (the *opposite* order). Subgroups of polycyclic groups are finitely generated and polycyclic; `h(K) <= h(G)` for `K <= G`, with equality only if `K` has finite index; `h` is additive in extensions. A group with a left order has no torsion.

## 0. Tools

**0.1 (Plante).** *Let `G != 1` be polycyclic and `P` a left order. There are a homomorphism `lambda: G -> R_(>0)` and a function `b: G -> R` with*

    b(gh) = b(g) + lambda(g) b(h),      b >= 0 on P,

*such that the affine action `g.y = lambda(g) y + b(g)` of `G` on the line has no common fixed point.*

Proof. The order gives an action of `G` on the line by increasing homeomorphisms without a common fixed point, such that `g > 1` if and only if `g(0) > 0` (the dynamical realization; see Deroin, Navas and Rivas, [arXiv:1408.5805](https://arxiv.org/abs/1408.5805)). Plante (*Solvable groups acting on the line*, Trans. Amer. Math. Soc. 278 (1983), 401-414) showed: every action of a polycyclic group on the line by increasing homeomorphisms without a common fixed point is semi-conjugate to an action by affine maps `y -> ay + b`, `a > 0`. We use this as it is quoted in Section 1.1, with Definition 2.1, of [arXiv:2209.00091](https://arxiv.org/abs/2209.00091). There semi-conjugate actions have no common fixed point, by definition. So there is a monotone map `q: R -> R` with `q(g(t)) = g.q(t)`, where the dot is the affine action. Turning the line around if necessary, `q` is non-decreasing. Choose the coordinate so that `q(0) = 0`, and let `g.y = lambda(g) y + b(g)`. Then `b(g) = g.0 = q(g(0)) >= q(0) = 0` for `g` in `P`. ∎

From the formula: `b(1) = 0`, `b(g^-1) = - b(g)/lambda(g)`. So `b(g) > 0` implies that `g` is positive, and `b(g) < 0` that `g` is negative. The set `G_b = {b = 0}` is a subgroup, the stabilizer of the point 0. It has infinite index: otherwise the orbit of 0 is finite, and its largest point is fixed by all elements. In particular `b != 0`.

**0.2.** *If `G` is virtually nilpotent, then `lambda = 1`, so `b` is a homomorphism `G -> R`, `b != 0`.*

Proof. Suppose `lambda(g) > 1`; replacing `g` by a power, `lambda(g) >= 3`. The affine map of `g` has exactly one fixed point, and some `k` in `G` moves this point. So `g` and `k g k^-1` have different fixed points and the same `lambda`, and `u = g^-1 k g k^-1` acts as a translation by some `t != 0`. The product of the elements `g^j u^(e_j) g^-j`, `j = 0, ..., n-1`, with `e_j` in `{0,1}`, acts as the translation by the sum of `e_j lambda(g)^j t`. These are `2^n` different elements, of length at most `Cn`. But a virtually nilpotent group has polynomial growth. ∎

**0.3 (a series).** Let `G != 1` be polycyclic with a left order. By 0.1 `G` has a non-zero homomorphism to `R`: `log lambda`, or `b` if `lambda = 1`. So `G/[G,G]` is infinite. Let `G^1` be the kernel of the map from `G` to `G/[G,G]` modulo torsion. Put `G^0 = G`, and continue with `G^1`, which again is polycyclic with a left order, and so on. We get

    G = G^0 > G^1 > ... > G^k = 1,       G^i/G^(i+1) = Z^(b_i),   b_i >= 1,   h = b_0 + ... + b_(k-1).

All `G^i` are normal in `G`. Choose any orders on the factors `Z^(b_i)`, and call `g != 1` positive if its class in `G^i/G^(i+1)` is positive, where `g` lies in `G^i` and not in `G^(i+1)`. This is a left order of `G`: a *lexicographic order*.

**0.4 (signs on `Z^d`).** Let `A` be a finite non-empty set of non-zero vectors in `Z^d`. A linear form `f: Z^d -> R` that is not zero on any element of `A` gives a sign pattern on `A`, and it comes from an order: `v` is positive if `f(v) > 0`, or if `f(v) = 0` and `v` is positive in a fixed order of the kernel of `f`. Every order of `Z^d` has on `A` the pattern of such a form. (By 0.2 there is a form `f_1 != 0` that is `>= 0` on positive vectors. Go on with the kernel of `f_1`, extend the forms to `Z^d`, and take `f_1 + e f_2 + e^2 f_3 + ...` with a small `e > 0`.) So the number of patterns on `A` is the number of regions into which the hyperplanes `{f : f(v) = 0}`, `v` in `A`, cut the space `R^d` of linear forms.

*Let `N` be the number of different lines through 0 that contain an element of `A`. If `d = 2`, there are exactly `2N` patterns. If `d > 2`, there are at least `2N`.* For `d = 2` this is clear. For `d > 2` choose a plane `U` in the space of forms such that vectors of `A` on different lines give different lines `{f in U: f(v) = 0}`; this holds for a generic `U`. The `N` lines cut `U` into `2N` sectors, and forms in different sectors have different patterns. ∎

**0.5.** *Let `0 <= i < k` and let `A` be the image of `B(r) n G^i` in `Z^(b_i)`, without 0. Then `o_G(r)` is at least the number of sign patterns of orders of `Z^(b_i)` on `A`.* Fix orders on all other factors in 0.3 and vary the order on this one. ∎

**0.6.** *`N` linear forms on `R^d` have together at most `(2N+1)^d` different vectors of signs in `{+,-,0}`.* Let `F(N,d)` be the largest number. A new form that is not zero cuts some of the old cells (sets with constant signs) into three; these cells meet its kernel, and different cells give different cells there. So `F(N,d) <= F(N-1,d) + 2F(N-1,d-1)`. With `F(0,d) = F(N,0) = 1`, induction gives `F(N,d) <= (2N-1)^d + 2(2N-1)^(d-1) = (2N-1)^(d-1)(2N+1) <= (2N+1)^d`. ∎

## 1. Theorem 2

**At least `h`.** By 0.3 we can refine the series to one with `h` infinite cyclic factors, `1 = K_0 < K_1 < ... < K_h = G`, `K_(i-1)` normal in `K_i`. Let `g_i` in `K_i` generate `K_i/K_(i-1)`. For each choice of signs there is a lexicographic order in which `g_1, ..., g_h` have these signs. (Normality of `K_(i-1)` in `K_i` is all that is needed.)

**At most `h`.** *Let `S` be a finite set with free signs in `G`, and `H` the subgroup generated by `S`. Then `|S| <= h(H)`.* Induction on `|S|`; the case of the empty set is clear. By restriction, all sign patterns on `S` occur for left orders of `H`. Let `V = H/[H,H] ⊗ R`; the images `v_s` of the elements `s` of `S` span `V`, and `V != 0` by 0.2.

Let `S_0` be the set of all `s` for which `v_s` occurs with non-zero coefficient in some linear relation between the vectors `v_s`, `s` in `S`. A generic relation

    sum over s in S_0 of  c_s v_s = 0

has all `c_s != 0`. Let `S_1` be the rest of `S`. The images of the elements of `S_1` are linearly independent modulo the span `V_0` of the `v_s`, `s` in `S_0`, so `V/V_0` has dimension `|S_1|`.

*`S_1` is not empty.* Otherwise `S = S_0`. Take a left order of `H` in which `s` has the sign of `c_s`, for all `s` in `S`. By 0.2 there is a non-zero homomorphism `b: H -> R` that is `>= 0` on positive elements. It factors through `V`, and `c_s b(v_s) >= 0` for all `s`. The sum of these numbers is 0, so `b(v_s) = 0` for all `s`, and `b = 0`. This is a contradiction.

Let `H_0` be generated by `S_0`. It lies in the kernel `K` of `H -> V/V_0`, and `H/K` is free abelian of rank `|S_1|`. By induction `|S_0| <= h(H_0) <= h(K)`, so `|S| = |S_0| + |S_1| <= h(K) + h(H/K) = h(H)`. ∎

**The number of patterns.** Take one element out of each pair in `F`: `g_1, ..., g_N`. Let `X` be the set of sign patterns on them, and `X_+` those in which `g_N` is positive. By the opposite orders `|X| = 2|X_+|`. If all sign choices on a set `T` of `m` of the elements `g_1, ..., g_(N-1)` occur in `X_+`, then by the opposite orders `T` and `g_N` together have free signs, so `m + 1 <= h`. By the lemma of Sauer and Shelah, a family of sign patterns on `N-1` elements in which no `h` elements have all sign choices has at most `C(N-1,0) + ... + C(N-1,h-1)` members. ∎

The same argument gives the statement "fast growth forces freedom": if in some group no `m` elements have free signs, then there are at most `2 (C(N-1,0) + ... + C(N-1,m-2)) <= 2 N^m` patterns on the `N = (|B(r)|-1)/2` pairs of `B(r)`, and `2N^m <= |B(r)|^m`. (For `m = 1` there is no element `!= 1`.)

## 2. The upper bound for all polycyclic groups

*Let `p_h(N)` be the largest number of sign patterns that the left orders of a polycyclic group of Hirsch length at most `h` can have on at most `N` elements `!= 1`. Then `p_h(N) <= h! (2N+1)^(h(h+1)/2)`.*

With `2N + 1 = |B(r)|` this is the last line of Theorem 1. We use induction on `h`; `p_0 = 1`. Let `G` have Hirsch length `h >= 1`, let `g_1, ..., g_N` be the elements, `P` a left order, and `(lambda, b)` as in 0.1.

*There are at most `h` possibilities for `lambda`.* Let `lambda != 1`. Since `R_(>0)` has no torsion, `lambda = 1` on `G^1`, and `b` is a homomorphism on `G^1`. For `x` in `G^1`

    b(g x g^-1) = b(g) + lambda(g) b(x) + lambda(gx) b(g^-1) = lambda(g) b(x).

So `b` restricted to `G^1` is an eigenvector of `G` in `Hom(G^1, R)` with character `lambda`, if it is not zero. It is not zero: otherwise `b` is a function on the commutative group `G/G^1`. Choose `a` with `lambda(a) != 1`. From `b(ac) = b(ca)` we get `b(c) = b(a)(lambda(c)-1)/(lambda(a)-1)` for all `c`, and then the point `-b(a)/(lambda(a)-1)` is fixed by all elements, a contradiction. Eigenvectors for different characters are linearly independent, and `Hom(G^1,R)` has dimension at most `h(G^1) <= h-1`. With `lambda = 1` this makes at most `h`.

*For given `lambda`*, the functions `b` with `b(gh) = b(g) + lambda(g)b(h)` form a vector space. It has dimension at most `h`, since `G` is generated by `h` elements (Section 1) and `b` is determined by its values on them. By 0.6 there are at most `(2N+1)^h` possibilities for the vector of signs of `b(g_1), ..., b(g_N)`. This vector determines the signs of all `g_i` with `b(g_i) != 0`. The other `g_i` lie in `G_b`, which has Hirsch length at most `h-1`. The group they generate depends only on the vector of signs, and `P` restricts to a left order on it. So the signs of these `g_i` have at most `p_(h-1)(N)` possibilities. Together `p_h(N) <= h (2N+1)^h p_(h-1)(N)`. ∎

## 3. Theorem 1

Consider the series of 0.3.

**All `b_i = 1`.** Then `G` acts on each factor `Z` by `1` or `-1`. A subgroup of finite index acts trivially on all factors, so it is nilpotent. By 0.2, applied to `G`, every left order has a homomorphism `b: G -> R`, `b != 0`, that is `>= 0` on `P`. Since `b_0 = 1`, its kernel is `G^1`, and `b` is determined up to a positive factor by its sign on a generator of `G/G^1`. All `g` outside `G^1` have the sign of `b(g)`. Going on with `G^1`, we see that every left order is lexicographic. So there are exactly `2^h` left orders. This is case 1.

**Some `b_i >= 2`, and `G` is virtually nilpotent.** `G^i` is finitely generated, so for some `c > 0` the image of `B(r) n G^i` in `Z^(b_i)` contains all vectors of length at most `cr`. They lie on at least `c' r^2` different lines, if `r` is large. By 0.5 and 0.4, `o_G(r) >= c'' r^2` for `r >= 1`. The upper bound is Theorem 2, since the sum there is at most `N^(h-1)` and `N <= |B(r)|`. This is case 2.

**`G` is not virtually nilpotent.** By the first case some `b_i >= 2`.

*Some `g` in `G` acts on some `Z^(b_i)` by a matrix `M` with an eigenvalue of absolute value `> 1`.* Suppose not. The determinants are `1` or `-1`, so all eigenvalues of all these matrices have absolute value 1. By Kronecker's theorem they are roots of unity. Their degrees are at most `h`, so their orders are bounded. The image of `G` in `GL(b_i, Z)` is solvable, so by Mal'cev's theorem a subgroup of finite index is triangular over `C` in a suitable basis. The diagonal entries are homomorphisms from a finitely generated group to a finite group. So a subgroup `G_*` of finite index in `G` acts on every factor `Z^(b_i)` by unipotent matrices. Then each `(G_* n G^i)/(G_* n G^(i+1))`, a subgroup of `Z^(b_i)`, has a finite series invariant under `G_*` with trivial action on the factors. So `G_*` is nilpotent, a contradiction.

Let `s` be such an eigenvalue. Replacing `g` by a power, `|s| >= 3`. Put `d = b_i`; then `d >= 2`, because `GL(1,Z)` is `{1,-1}`. Let `f: Z^d -> C` be linear, not zero, with `f(Mv) = s f(v)`. Choose `v` in `Z^d` with `f(v) != 0`, and `x` in `G^i` with image `v`. The elements

    x^(e_0) · g x^(e_1) g^-1 · g^2 x^(e_2) g^-2 · ... · g^(n-1) x^(e_(n-1)) g^-(n-1),    e_j in {0,1},

lie in `G^i`, have length at most `Cn`, and their images in `Z^d` are the sums of the `e_j M^j v`. The values of `f` on these images are `f(v)` times the sum of the `e_j s^j`. They are different for different `(e_j)`: in the difference of two of them the highest term has absolute value `|s|^m`, and the sum of the lower ones is at most `(|s|^m - 1)/(|s| - 1) < |s|^m`.

So we have a set `Y` of `2^n` vectors in `Z^d`. If they lie on at least `2^(n/2)` lines through 0, not counting the vector 0, then `o_G(Cn) >= 2^(n/2)` by 0.5 and 0.4. Otherwise one line `L` contains at least `2^(n/2)` elements of `Y`. One of the first two basis vectors, say `e`, is not on `L`. The vectors `e + y`, `y` in `L n Y`, lie on different lines through 0, and they are images of elements of length at most `C'n` in `G^i`. So `o_G(C'n) >= 2^(n/2)`. This gives `o_G(r) >= e^(cr)` for large `r`, and after making `c` smaller for all `r >= 1`, as `o_G(1) >= 2`. The upper bound follows from Section 2, as `|B(r)|` is at most exponential. This is case 3. ∎

## 4. Theorem 3

**`Z^d`.** For `d = 1` there are two orders. Let `d >= 2`. The upper bound is Theorem 2 with `D = h = d`. For the lower bound let `B` be the set of non-zero integer vectors of Euclidean length at most `r`; up to a constant factor in `r` this is the ball. By 0.4 we count the regions of the arrangement of the hyperplanes `v^⊥`, `v` in `B`, in `R^d`. By Zaslavsky's theorem the number of regions is the sum of `|mu(0,F)|` over all flats `F` (intersections of some of the hyperplanes), and each term is at least 1. So there are at least as many regions as flats of dimension 1. These correspond to the hyperplanes `W` of `R^d` that are spanned by elements of `B`; let `w` be their number.

Let `T` be the number of linearly independent `(d-1)`-tuples of elements of `B`. Then `T >= c r^(d(d-1))`: there are about `r^(d(d-1))` tuples, and in a dependent one some vector lies in the span of the others, which leaves at most `C r^(d(d-2)) r^(d-2)` tuples. Each independent tuple spans one `W`. Let `u_W` be the primitive integer vector orthogonal to `W`. The lattice `W n Z^d` has covolume `|u_W|`, which is at most `R = r^(d-1)`. It contains `d-1` independent vectors of length at most `r`, so it has a fundamental domain of diameter at most `Cr`, and at most `C R/|u_W|` elements of length at most `r`. So `W` is spanned by at most `(CR/|u_W|)^(d-1)` tuples. The tuples with `|u_W| <= δR` are at most

    sum over integer vectors u, 0 < |u| <= δR, of (CR/|u|)^(d-1)   <=   C_1 R^(d-1) · δR   =   C_1 δ r^(d(d-1)),

where `C_1` does not depend on `δ`. Choose `δ` so small that this is at most `T/2`. All other `W` are spanned by at most `(C/δ)^(d-1)` tuples each. So `w >= (T/2)(δ/C)^(d-1) >= c' r^(d(d-1))`.

For `Z^2` with the usual generators: the number of patterns is twice the number of lines through 0 that meet the ball, so it is the number of primitive vectors `(a,b)` with `|a| + |b| <= r`. There are `4 phi(k)` of them with `|a| + |b| = k`.

**The Heisenberg group** consists of the triples of integers with `(a,b,c)(a',b',c') = (a+a', b+b', c+c'+ab')`. Let `z = (0,0,1)`, which is central. With the generators `(1,0,0)` and `(0,1,0)`, elements of length at most `r` have `|a|, |b| <= r` and `|c| <= r^2`, and there is a constant `K` such that all elements with `|a|, |b| <= r/K` and `|c| <= r^2/K` have length at most `r`. For a primitive vector `v = (p,q)` let `w_v = (p,q,0)`. The elements over multiples of `v` form the group `Z^2` generated by `w_v` and `z`.

Let `P` be a left order and `b` the homomorphism of 0.2. It is a linear form on `Z^2 = {(a,b)}`.

*Upper bound.* (i) If `b` is not zero on any primitive vector `v` of length at most `2r`, then the pattern on `B(r)` is determined by the pattern of `b` on `Z^2` and the sign of `z`. By 0.4 these are at most `C r^2` patterns. (ii) Let `b(v) = 0` for a primitive `v`, `|v| <= 2r`. For given `v` there are two choices for `b` up to a positive factor. The elements outside `<w_v, z>` have the sign of `b`. The elements of `B(r)` in this group are of the form `w_v^i z^m` with `|i| <= 2r/|v|` and `|m| <= 2r^2`, since `w_v^i = (ip, iq, pq i(i-1)/2)`. By 0.4 there are at most `C (r/|v|) r^2` patterns on them. The sum over all `v` is at most `C r^3` times the sum of `1/|v|` over integer vectors with `0 < |v| <= 2r`, so at most `C' r^4`.

*Lower bound.* Let `v` be primitive with coordinates at most `r/K`, let `b` be a form with `b(v) = 0`, and let `<w_v, z>` have the order of a linear form `f` with `f(z) = 1` and `f(w_v) = -t`, where `t` is not a whole number and `|t| < r^2/K - 1`. Then `w_v z^m` is positive exactly for `m > t`. So for given `v` there are at least `c r^2` patterns on `B(r)`. In all of them the elements `(v,m)` with `|m| <= r^2/K` do not all have the same sign. For any `v' != v, -v` in place of `v`, primitive with coordinates at most `r/K`, they have the same sign, that of `b(v')`. So the pattern determines `v` up to sign, and there are at least `c' r^2 · c r^2` patterns.

**`T_n x Z`.** `T_n` is built from `T_(n-1)` by adding `g_n`, which acts on `T_(n-1)` by the automorphism that inverts `g_(n-1)` and fixes the other generators. (It respects the relations.) So the elements of `T_n x <z>` have the unique form

    g_n^(a_n) ... g_1^(a_1) z^c,

and multiplying by a generator changes one exponent by 1 and perhaps the sign of another one. So the length of this element for the generators `g_i, z` is `|a_1| + ... + |a_n| + |c|`. The squares `g_i^2` and `z` generate a free abelian subgroup of finite index. For `n >= 2` the elements `g_1, ..., g_(n-1)` are conjugate to their inverses, so homomorphisms to `R` vanish on them. The series of 0.3 for `T_n` has all `b_i = 1`, so `T_n` has `2^n` left orders. For `T_1 x Z = Z^2` the growth is `r^2`. Let `n >= 2`.

For real numbers `R, J >= 1` let `X_n(R,J)` be the set of all elements `!= 1` of `T_n x <z>` with `|a_i| <= R` and `|c| <= J`.

*Upper bound: the number `f_n(R,J)` of sign patterns on `X_n(R,J)` is at most `C_n R^n J`.* For `n = 1` this follows from 0.4. Let `n >= 2`, let `P` be a left order and `b` as in 0.2; `b` is a linear form in `(a_n, c)`. (i) If `b` is not zero on any primitive vector in the box `|a_n| <= R`, `|c| <= J`, the pattern is determined by the pattern of `b` on this box, and by the order of `T_(n-1)`. By 0.4 this gives at most `C R J 2^(n-1)` patterns. (ii) Let `b(v) = 0` for a primitive `v = (p,q)` in the box; up to sign and a positive factor `v` determines `b`. The kernel of `b` is generated by `T_(n-1)` and `u = g_n^p z^q`. If `p` is odd, it is isomorphic to `T_n` and has `2^n` left orders. If `p` is even, it is `T_(n-1) x <u>`, and since `g_n^(ip) z^(iq) = u^i`, the elements of the box that lie in it form a subset of `X_(n-1)(R, J_v)`, where `J_v >= 1` is the largest `i` such that `iv` lies in the box. The box has at most `9RJ` elements `v`. So

    f_n(R,J) <= C R J 2^(n-1) + 2·9RJ·2^n + 2 · sum over v with p even of C_(n-1) R^(n-1) J_v.

Here `(0,1)` and `(0,-1)` have `J_v <= J`; the vectors `(1,0)` and `(-1,0)` have `p` odd; and if `p, q != 0`, then `J_v <= min(R/|p|, J/|q|) <= (RJ/|pq|)^(1/2)`. The sum of `|p|^(-1/2)` over `1 <= |p| <= R` is at most `4 R^(1/2)`, and the same holds for `q`. So the sum of all `J_v` is at most `2J + 16 RJ <= 18 RJ`, and `f_n(R,J) <= C_n R^n J`.

For `R = J = r` this gives `o(r) <= C r^(n+1)`.

*Lower bound.* Let `R >= 2` be a whole number. Call a left order of `T_n x <z>` *mixed* if the elements `y z` with `y` in `T_n`, all `|a_i| <= R`, do not all have the same sign. Let `m_n(R)` be the number of sign patterns of mixed orders on `X_n(R,1)`. Then `m_1(R) >= R`: in `Z^2`, let `g_1^a z` be positive exactly for `a > t`, `t` not a whole number, `|t| < R`. For `n >= 2` let `p` be even with `|p| <= R-1`, and `u = g_n^p z`. The kernel of the homomorphism `b(a_n, c) = a_n - pc` is `T_(n-1) x <u>`. Give it a mixed order, and give the elements outside the sign of `b`. In this left order the elements `g_n^a y z`, `y` in `T_(n-1)` with exponents at most `R`, all have the same sign if `a != p` and `|a| <= R`: plus for `a > p` and minus for `a < p`. For `a = p` they are the elements `u y`, and they do not all have the same sign. So the order is mixed, and its pattern determines `p` and the pattern of the mixed order on `X_(n-1)(R,1)`, with `u` in place of `z`. There are at least `R/2` such `p`. So `m_n(R) >= (R/2) m_(n-1)(R)`, and `m_n(R) >= c R^n`.

Now let `R` be the whole part of `r/(n+1)`, so that `X_n(R,R)` lies in `B(r)`; we may assume `R >= 2`. For a primitive vector `v = (p,q)` in the box `|p|, |q| <= R` with `p` even let `b` be a linear form in `(a_n, c)` with kernel spanned by `v`, and give its kernel `T_(n-1) x <u>`, `u = g_n^p z^q`, a mixed order. In the resulting left order the elements `g_n^p y z^q = u y`, `y` as before, do not all have the same sign, and for primitive vectors other than `v` and `-v` they do. So the pattern on `B(r)` determines `v` up to sign and the pattern on `X_(n-1)(R,1)`. The number of primitive `v` with even `p` in the box is at least `c R^2`: every primitive vector `(p,q)` in the box of half the size goes to such a `v` under one of the three injective maps `(p,q) -> (p,q), (q,p), (p+q,q)`. So `o(r) >= c R^2 m_(n-1)(R) >= c' r^(n+1)`. ∎

**Degree 1 does not occur.** If `o_G(r) ~ r^k` with `k >= 0` for a finitely generated group `G` with a left order and of polynomial growth, then by Theorem 1 `k = 0` or `k >= 2`. (We do not know whether other groups can have `o_G(r) ~ r`.)

## 5. The free group

Let `F` be the free group on two generators, and `Q = F/K = <a,b | bab^-1 = a^2>` the Baumslag-Solitar group `BS(1,2)`. `Q` has a left order and exponential growth. By a theorem of Lyndon (*Cohomology theory of groups with a single defining relation*, Ann. of Math. 52 (1950), 650-665) the module `K/[K,K]` is free over `Z[Q]` with the class of the relator `w = b a b^-1 a^-2` as a basis, as `w` is not a proper power. For each `q` in `Q` of length at most `r` choose a word `x_q` of length at most `r` for it. The elements `x_q w x_q^-1` have length at most `2r+5`, and their classes in `K/[K,K]` are part of a basis of this free abelian group. So all sign choices for them occur in orders of `K/[K,K]`, and with orders of `[K,K]` and of `Q` we get lexicographic left orders of `F`. So `o_F(2r+5) >= 2^(|B_Q(r)|) >= exp(exp(cr))`, and arbitrarily many elements have free signs. ∎
