---
rg: 2
id: cheap-copies-and-doubled-switch-are-not-mf-proof
kind: route
title: "Count quiet matrices that live where c is far from 1: two switches triple them, the doubling letter only doubles them"
target: cheap-copies-and-doubled-switch-are-not-mf
requires: []
---

"Copies are free" and the counting of quiet matrices are from the lamp paper (`notes/short-proof/lamps.tex`); the use of `A <= [P,P]` is from the work on a locally indicable group that is not hyperlinear. Everything needed is proved here.

## 0. Setting

Fix unitary `d x d` matrices `g^` as in the theorem (`d` varies along a sequence), and suppose that `||c^ - 1||` does not tend to 0. We may assume `(g^-1)^ = (g^)*` and `1^ = 1` (if `g = g^-1`, replace `g^` by a self-adjoint unitary matrix near it, which exists as `(g^)^2 = 1 + o(1)`), and, after passing to a subsequence, `||c^ - 1|| >= delta_0 > 0` throughout. We derive a contradiction. `o(1)` is a number that tends to 0 along the sequence. It may depend on finitely many elements of `G` and on constants and functions chosen before, *but never on the matrix `v` to which something is applied*.

Let `X` be the space of all `d x d` matrices with `<u,v> = trace(u* v)` and `|v|^2 = <v,v>`. An element `g` acts on `X` by `gv = g^ v g^*`. This is unitary, and an identity between finite linear combinations of elements of `G` holds on every `v` up to `o(1)|v|`. A matrix `m` also acts by multiplication from the left, `v -> mv`, with norm `||m||`; and `g(mv) = (g^ m g^*)(gv)`.

Let `S` be a finite symmetric set of generators of `A`. On `X` let `Delta = sum_(s in S) (1-s)*(1-s)`, and

    E(v)^2 = <Delta v, v> = sum_(s in S) |sv - v|^2,     E_i(v)^2 = sum_(s in S) |s_i v - v|^2.

If `a in A` is a word of length `l` in `S`, then `|av - v| <= l E(v) + o(1)|v|`.

*The position of `v`.* Let `h = (c^ - 1)*(c^ - 1)`, a matrix with eigenvalues in `[0,4]`. For a continuous function `f` on `[0,4]` let `f(h)` act on `X` from the left. If `g in G` commutes with `c`, then `g^ h g^* - h` is `o(1)`; so `f(h)` commutes, up to `o(1)` in norm, with the action of `g` and with left multiplication by `g^` (approximate `f` by a polynomial). In particular it commutes with `Delta` up to `o(1)`.

## 1. Copies are free

Let `l` be such that every `d_oo(s)`, `s in S`, is a word of length at most `l` in `S`, and `K = (l^2+1)|S|`.

**Lemma 1.** Let `F` and `F'` be disjoint finite sets of rooms. For every `kappa_0 > 0` there are averages `Lambda_i` (`i in F`) of finitely many words in elements of `A`, self-adjoint operators on `X` with eigenvalues in `[0,1]`, and a constant `C'`, such that for all `v in X` (they depend on `F`, `F'`, `kappa_0`, but not on `v` or on the term of the sequence; `K` depends only on `S` and `d_oo`)

- (a) `sum_(i in F) E_i(Lambda_i v)^2 <= K E(v)^2 + o(1)|v|^2`;
- (b) `|z_k Lambda_i v - Lambda_i v| <= kappa_0 |v| + o(1)|v|` for `i in F`, `k in F'`;
- (c) `|Lambda_i v|^2 >= |v|^2 - C' E(v)^2 - o(1)|v|^2`.

*Proof.* *An identity.* For every `s in A` there are finitely many `u_j, v_j, h_j in P` with `1 - s = sum_j (u_j - v_j)(1 - h_j)` in the group ring of `P`. For a commutator put `w = g^-1 h^-1`; then `1 - g h g^-1 h^-1 = (hg - gh)w = (1-h)(1-g)w - (1-g)(1-h)w`, and `(1-h)(1-g)w = (w - hw)(1 - w^-1 g w)`, similarly for the other term. For products use `1 - ab = (1-a) + a(1-b)`. As `A <= [P,P]`, this gives all `s`.
Fix such an identity for each `s in S`, and let `U` be the finite set of all `u_j, v_j` that occur.

*Homomorphisms.* For `k in N` the map `d_(k)(b) = d_oo(b) d_k(b)^-1` is a homomorphism `P -> A`, by (C1), its image commutes with `d_k(P)`, and `d_oo(b) = d_k(b) d_(k)(b)`.

*The averages.* For `i in F` let `O_i` be the set of all `d_k(u)` (`k in F`, `k != i`, `u in U`), all `d_(i)(u)` (`u in U`) and all `z_k = d_k(z)` (`k in F'`), with their inverses. It is a finite symmetric subset of `A` that commutes with `d_i(P)`. Each `r in O_i` acts by its own matrix. Let `M_i` be the average of `(1+r)/2` over `r in O_i`; it is self-adjoint with eigenvalues in `[0,1]`. Let `Lambda_i = M_i^q`.

*Forgetting.* `|(1-r)v|^2 = 2 Re<v,(1-r)v>` for `r in O_i`, so `<v,(1-M_i)v>` is the average of `|(1-r)v|^2/4` over `O_i`. So `|(1-r)Lambda_i v|^2 <= 4|O_i| <v, M_i^(2q)(1-M_i)v> <= (2|O_i|/q)|v|^2`, since `2q s^(2q)(1-s) <= 1` on `[0,1]`. Put `kappa = sqrt(2 max|O_i|/q)`. This gives (b) for `kappa <= kappa_0`. Taking adjoints, `|Lambda_i(1-r)v| <= kappa|v|`, and so `|Lambda_i(u'-v')w| <= 2 kappa|w|` for `u', v' in O_i`.
(c) follows from `|v|^2 - |Lambda_i v|^2 = <v,(1-M_i^(2q))v> <= 2q<v,(1-M_i)v>`, since each `r in O_i` is a word in `S`.

*Now let `s in S`,* and let `s'` be `d_k(s)` with `k in F`, `k != i`, or `d_(i)(s)`. Apply `d_k` or `d_(i)` to the identity for `s`. So `1 - s' = sum_j (u'_j - v'_j)(1 - h'_j)` with `u'_j, v'_j in O_i` and `h'_j in A`, and

    (*)   |Lambda_i(1-s')w| <= 2 kappa sum_j |(1-h'_j)w| + o(1)|w|.

`C` stands for constants that may depend on `F`, but not on `q`. Put `u = (1 - d_oo(s))v` and `y_i = (1-s_i)Lambda_i v`. As `O_i` commutes with `s_i`, `y_i = Lambda_i(1-s_i)v + o(1)|v|`. So `|y_i| <= C E(v) + o(1)|v|`, and `|u| <= l E(v) + o(1)|v|`.

- `|y_i - Lambda_i u| <= C kappa E(v) + o(1)|v|`. For `1 - d_oo(s) = (1-s_i) + s_i(1-d_(i)(s))`, `s_i` commutes with `Lambda_i` up to `o(1)`, and `|Lambda_i(1-d_(i)(s))v| <= C kappa E(v) + o(1)|v|` by (*).
- `|Lambda_k y_i| <= C kappa E(v) + o(1)|v|` for `k != i` in `F`. Use (*) in room `k` with `s' = s_i`, `w = Lambda_i v`; there `h'_j = d_i(h_j)` commutes with `O_i`, so `(1-h'_j)Lambda_i v = Lambda_i(1-h'_j)v + o(1)|v|`.

So, up to errors of size `C kappa E(v)^2 + o(1)|v|^2`: for `i != k`, `<y_i,y_k> ~ <y_i,Lambda_k u> = <Lambda_k y_i,u> ~ 0`; and `Re<y_i,u> ~ <Lambda_i u,u> >= |Lambda_i u|^2 ~ |y_i|^2`. Hence `0 <= |u - sum_i y_i|^2 <= |u|^2 - sum_i |y_i|^2 + C kappa E(v)^2 + o(1)|v|^2`. Choose `q` so large that `C kappa <= 1` and `kappa <= kappa_0`. Then `sum_i |y_i|^2 <= (l^2+1)E(v)^2 + o(1)|v|^2`. Add up over `s in S`. QED

## 2. Quiet matrices in a certain position

For a continuous `phi : [0,4] -> [0,1]` let `Psi_phi = Delta + phi(h)` on `X`, self-adjoint without negative eigenvalues, and let `D_lambda(phi)` be the number of its eigenvalues that are at most `lambda`. If `phi = 1` near 0, this counts matrices that are quiet and live where `c^` is far from 1.

**Lemma 2.** Let `0 < lambda <= 1/2`, let `U` be spanned by the eigenvectors of `Psi_phi` with eigenvalue at most `lambda`, and let `f : [0,4] -> [0,1]` be continuous with `f = 0` wherever `phi < 1`. Then `|f(h)v| <= o(1)|v|` for `v in U`.

*Proof.* Let `Q` be the projection onto `U`, `f = f(h)`, `T = Q f^2 Q` and `Y = Psi_phi Q`, so `0 <= Y <= lambda`. As `phi f^2 = f^2` and `Delta >= 0`, `T <= Q f Psi_phi f Q`, and this is `Q f^2 Psi_phi Q + o(1) = T Y + o(1)`. Let `u` be a unit vector with `Tu = ||T||u`. Then `||T|| <= Re<TYu,u> + o(1) = ||T||<Yu,u> + o(1) <= lambda||T|| + o(1)`. So `||T|| = o(1)`. QED

**The two functions.** Let `phi = 1` on `[0,1/2]` and `phi = 0` on `[9/10,4]`; let `psi = 1` on `[0,3/10]` and `psi = 0` on `[1/2,4]`; both continuous with values in `[0,1]`. So `psi = 0` wherever `phi < 1`.

**Proposition 3 (switches multiply).** For all small enough `lambda > 0`, at late terms, `D_lambda(psi) >= (5/2) D_(3 lambda)(phi)`.

*Proof.* Let `n >= 100K`, let `F` consist of `n` rooms, and `F' = {k(1),k(2)}` of two others. Take `Lambda_i` from Lemma 1 with `kappa_0 = 1/1000`, and then `lambda <= 1/6` with `3 lambda C' <= 1/100`. Let `U` be spanned by the eigenvectors of `Psi_phi` with eigenvalue at most `3 lambda`, and `D = dim U`. For `v in U` we have `E(v)^2 <= 3 lambda|v|^2`. For `i in F` let

    T_i : U + U + U -> X,     T_i(v_0,v_1,v_2) = Lambda_i v_0 + x^_(k(1)) Lambda_i v_1 + x^_(k(2)) Lambda_i v_2,

where the matrices `x^` are factors on the left.

*The three parts are nearly perpendicular.* Let `k = k(1)` or `k(2)`, and let `u' = Lambda_i w'` or `u' = x^_(k') Lambda_i w'` with the other `k'`; `w, w' in U`. Let `f` be continuous with `f = 1` on `[0,1/4]`, `f = 0` on `[1/2,4]`. By Lemma 2, `f(h)w = o(1)|w|`. There is a continuous function `zeta` on the circle with `(1-omega) zeta(omega) = 1 - f(|1-omega|^2)` and `|zeta| <= 2`. So `w = (1-c^) zeta(c^) w + o(1)|w|`. Put `m = Lambda_i zeta(c^) w`. As `c` commutes with `A` and `x_k`,

    x^_k Lambda_i w = (1-c^) x^_k m + o(1)|w|.

Now act with the check `z_k`. It moves `Lambda_i w'` by at most `|w'|/1000`, and it commutes with `x_(k')`, since `z_k in A_k`; so it moves `u'` by at most `(1/1000 + o(1))|w'|`. It moves `m` by at most `(2/1000 + o(1))|w|`. And `z^_k x^_k z^_k^* = c^ x^_k + o(1)`. So `<u', x^_k m> = <z_k u', z_k(x^_k m)>` differs from `<u', c^ x^_k m>` by at most `(1/250 + o(1))|w'||w|` (note `|m| <= 2|w|`). Hence

    |<u', x^_k Lambda_i w>| <= (1/250 + o(1))|w'||w| .

With (c) this gives `|T_i(v_0,v_1,v_2)|^2 >= (9/10)(|v_0|^2+|v_1|^2+|v_2|^2)` at late terms.

*In some room the result is very quiet.* For `u in X` consider `<Psi_psi g_i^-1 u, g_i^-1 u>`. Since `s g_i^-1 = g_i^-1 s_i`, the part with `Delta` is `E_i(u)^2 + o(1)|u|^2`. Let `e in U` be a unit vector and `u = Lambda_i e` or `u = x^_k Lambda_i e`, `k in F'`. As `s_i` commutes with `x_k`, `E_i(u)^2 = E_i(Lambda_i e)^2 + o(1)`. And `psi(h)` commutes up to `o(1)` with `g_i`, `x^_k` and `Lambda_i`, and `psi(h)e = o(1)` by Lemma 2. So the part with `psi(h)` is `o(1)`. Add up over an orthonormal basis `e` of `U`, over the three places, and over `i in F`. By Lemma 1(a) the sum is at most `3D(3 lambda K + o(1))`.
So for some `i` the quadratic form `v -> <Psi_psi g_i^-1 T_i v, g_i^-1 T_i v>` on `U+U+U` has trace at most `3D(3 lambda K/n + o(1)) <= 3D(3 lambda/100 + o(1))`. So at most `3D(6/100 + o(1))` of its `3D` eigenvalues are larger than `lambda/2`. On the span of the other eigenvectors the form is at most `(lambda/2)|v|^2 <= lambda|T_i v|^2`. The space of all `g_i^-1 T_i v` for these `v` has dimension at least `3D(94/100 - o(1)) >= (5/2)D`, and on it `<Psi_psi w,w> <= lambda|w|^2`. So `Psi_psi` has at least `(5/2)D` eigenvalues that are at most `lambda`. QED

**Proposition 4 (the letter t only doubles).** For every `lambda` in `(0,1/6]`, at late terms, `D_lambda(psi) <= 2 D_(3 lambda)(phi)`.

*Proof.* Let `p(y) = y(4-y)`. For `|w| = 1` we have `|w^2-1|^2 = |w-1|^2|w+1|^2 = p(|w-1|^2)`. As `t^ c^ t^* = (c^)^2 + o(1)`, `t^ h t^* = p(h) + o(1)`. And `t` commutes with `A`. So the action of `t` carries `Psi_phi` to `Psi' = Delta + phi(p(h))`, up to `o(1)`. By Weyl's inequality `Psi'` has at most `D_(3 lambda)(phi)` eigenvalues `<= 2 lambda`, at late terms.

There are continuous `f_0, f_1, f_2 : [0,4] -> [0,1]` with `f_0^2+f_1^2+f_2^2 = 1`, `f_0 = 0` on `[3/10,4]`, `f_1 = 0` outside `[1/4,37/10]`, `f_2 = 0` on `[0,35/10]`. (Then `f_0 = 1` on `[0,1/4]`.) We have `psi f_0 = f_0`; `phi(p) f_1 = 0`, since `p >= 9/10` on `[1/4,37/10]`; and `phi f_2 = 0`.

Let `U` be spanned by the eigenvectors of `Psi_psi` with eigenvalue at most `lambda`. Suppose that `dim U` is larger than the number of eigenvalues `<= 2 lambda` of `Psi'` and of `Psi_phi` together. Then there is a unit vector `v in U` such that `f_1(h)v` is perpendicular to the eigenvectors of `Psi'` for these eigenvalues, and `f_2(h)v` to those of `Psi_phi`. So

    <Delta f_1 v, f_1 v> = <Psi' f_1 v, f_1 v> >= 2 lambda |f_1 v|^2,     <Delta f_2 v, f_2 v> = <Psi_phi f_2 v, f_2 v> >= 2 lambda |f_2 v|^2 .

By Lemma 2, with `psi` in place of `phi`, `|f_0 v|^2 = o(1)`, so the sum of the right sides is `2 lambda(1 - o(1))`. But `Delta <= Psi_psi`, and `sum_j <Psi_psi f_j v, f_j v> = Re<sum_j f_j^2 Psi_psi v, v> + o(1) = <Psi_psi v,v> + o(1) <= lambda + o(1)`. This is a contradiction at late terms. QED

## 3. There is something to count

**Proposition 5.** For every `lambda > 0`, at late terms, `D_(3 lambda)(phi) >= 1`.

*Proof.* Let `eps = o(1)` bound `||t^ h t^* - p(h)||` and all `||h s^ - s^ h||`, `s in S`. By Weyl's inequality the eigenvalues of `h` and of `p(h)`, in decreasing order, differ by at most `eps`. Let `M(a)` be the number of eigenvalues of `h` above `a`.

Let `y = ||h||` be the largest eigenvalue. Then `y(4-y) = p(y) <= y + eps`, so `y(3-y) <= eps`. As `y >= delta_0^2`, we get `y > 2` at late terms. So `M(93/100) >= 1`. If `1/4 < y' < 15/4`, then `p(y') > 15/16`. So `h` has at most `M(15/16 - eps) <= M(93/100)` eigenvalues in this interval, and so `M(9/10) <= M(1/4) <= 2 M(93/100)`.

*A good place to cut.* For `a in [9/10,93/100]` let `e_a` be the projection onto the eigenvectors of `h` with eigenvalue `> a`. For a unitary `u` with `||hu - uh|| <= eps` let `h' = u h u*`, with orthonormal eigenvectors `b'_j` and eigenvalues `y'_j`, and let `b_i, y_i` be those of `h`. Then `|e_a - u e_a u*|^2 = sum_(i,j) |[y_i > a] - [y'_j > a]| |<b_i,b'_j>|^2`. Integrate over `a`: the pair `(i,j)` contributes at most `|y_i - y'_j| |<b_i,b'_j>|^2`, and nothing unless `y_i > 9/10` or `y'_j > 9/10`.
For fixed `i`, `sum_j |y_i - y'_j| |<b_i,b'_j>|^2 <= |(h-h')b_i| <= eps` by Cauchy-Schwarz, similarly for fixed `j`. So the integral is at most `2 eps M(9/10)`. Take `u = s^` and add up over `s in S`: for some `a`,

    sum_(s in S) |s^ e_a - e_a s^|^2 <= (200/3)|S| eps M(9/10) <= (400/3)|S| eps M(93/100) <= (400/3)|S| eps |e_a|^2 .

The matrix `v = e_a in X` is not 0, `E(v)^2 = o(1)|v|^2`, and `phi(h)v = 0`, since `phi = 0` on `[9/10,4]`. So `<Psi_phi v,v> <= 3 lambda|v|^2` at late terms. QED

**The end.** Take `lambda` small enough for Proposition 3, and a late term. By Propositions 3, 4 and 5, `(5/2)D <= D_lambda(psi) <= 2D` with `D = D_(3 lambda)(phi) >= 1`. This contradiction proves the theorem. QED

*Where finite size is used:* the number `D` is finite.

## 4. If c has finite order

Let `c` have finite order `r`, let it commute with `A`, all `g_k` and all `x_k`, and assume (C1)-(C3), but not (C4). Suppose again that `||c^ - 1||` does not tend to 0. We may assume `(c^)^r = 1`, and, for a subsequence, that one fixed root of unity `omega != 1` is an eigenvalue of `c^`, with eigenprojection `e_0 != 0`. As `e_0` is a polynomial in `c^`, it commutes up to `o(1)` in norm with `A`, `g_k` and `x_k`. Let `D_lambda` be the number of eigenvalues `<= lambda` of `Delta + (1-e_0)`, where `1-e_0` acts from the left. The proofs of Lemma 2 and Proposition 3, with `1-e_0` in place of both `phi(h)` and `psi(h)` and with `zeta = 1/(1-omega)` (choose `kappa_0` small enough for `|1-omega|`), gives `D_lambda >= (5/2) D_(3 lambda) >= (5/2) D_lambda`. So `D_lambda = 0`. But let `v = e_0`. For `s in S` the matrix `s^ e_0 - e_0 s^` has norm `o(1)` and rank at most twice the rank of `e_0`, and `|e_0|^2` is the rank of `e_0`. So `E(v)^2 <= o(1)|v|^2`, and `(1-e_0)v = 0`, so `D_lambda >= 1` at late terms. This is a contradiction. QED
