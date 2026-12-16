---
rg: 2
id: cheap-copies-and-doubled-switch-are-not-mf-proof
kind: route
title: "Count quiet matrices that live where c is far from 1: two switches nearly triple their number, but the doubling letter lets them satisfy at most twice as many conditions"
target: cheap-copies-and-doubled-switch-are-not-mf
requires: []
---

**The idea.** A matrix is *quiet* if the generators of `A` hardly move it and it has hardly a part where `c^` is near 1. Let `D` be the number of dimensions of the quiet matrices. In one room most of them become much quieter. Two switches then make a space of more than `(9/4)D` dimensions out of these, and the zoom shows us this space from outside. On the other hand, a quiet matrix is 0 as soon as two pieces of it are perpendicular to the `D` dimensions that we started with; this is where the letter `t` is used. These are only `2D` conditions. So `D = 0`, and this can be excluded if `c^` is not near 1.

"Copies are free" and the counting of quiet matrices are from the lamp paper (`notes/short-proof/lamps.tex`); the use of `A <= [P,P]` is from the work on a locally indicable group that is not hyperlinear. Everything needed is proved here.

## 0. Setting

Fix unitary `d x d` matrices `g^` as in the theorem (`d` varies along a sequence), and suppose that `||c^ - 1||` does not tend to 0. We may assume `(g^-1)^ = (g^)*` and `1^ = 1` (if `g = g^-1`, replace `g^` by a self-adjoint unitary matrix near it, which exists as `(g^)^2 = 1 + o(1)`), and, after passing to a subsequence, `||c^ - 1|| >= delta_0 > 0` throughout. We derive a contradiction. `o(1)` is a number that tends to 0 along the sequence. It may depend on finitely many elements of `G` and on constants and functions chosen before, *but never on the matrix `v` to which something is applied*. *Late* means: far enough in the sequence.

Let `X` be the space of all `d x d` matrices with `<u,v> = trace(u* v)` and `|v|^2 = <v,v>`. An element `g` acts on `X` by `gv = g^ v g^*`. This keeps lengths, and an identity between finite linear combinations of elements of `G` holds on every `v` up to `o(1)|v|`. A matrix `m` also acts by multiplication from the left, `v -> mv`, with `|mv| <= ||m|| |v|`; and `g(mv) = (g^ m g^*)(gv)`.

Let `S` be a finite symmetric set of generators of `A`. For `v in X` let

    E(v)^2 = sum_(s in S) |sv - v|^2,     E_i(v)^2 = sum_(s in S) |s_i v - v|^2   (i a room).

If `a in A` is a word of length `l` in `S`, then `|av - v| <= l E(v) + o(1)|v|`.

*The position of `v`.* Let `h = (c^ - 1)*(c^ - 1)`, a matrix with eigenvalues in `[0,4]`. For a continuous function `f` on `[0,4]` let `f(h)` act on `X` from the left. If `g in G` commutes with `c`, then `g^ h g^* - h` is `o(1)`; so `f(h)` commutes up to `o(1)` in norm with `g^`, and with the action of `g` (approximate `f` by a polynomial).

*The doubling.* Let `tau = t^-1`, so `c tau = tau c^2`, and let `p(y) = y(4-y)`. If `|w| = 1`, then `|w^2-1|^2 = |w-1|^2 |w+1|^2 = p(|w-1|^2)`. So `h tau^ = tau^ p(h) + o(1)`, and `f(h) tau^ = tau^ f(p(h)) + o(1)` for every continuous `f`.

*Five functions* on `[0,4]`, continuous, with values in `[0,1]`: `low` is 1 on `[0,1/2]` and 0 on `[9/10,4]`; `far` is 0 on `[0,5/2]` and 1 on `[7/2,4]`; `off` is 0 on `[0,1/4]` and 1 on `[1/2,4]`; `mid = (1 - far) off`; and `top` is 0 on `[0,9/10]`, larger than 0 on `(9/10,4]`, and 1 on `[93/100,4]`. The point is that `p >= 15/16` on `[1/4,7/2]`, and `mid = 0` elsewhere. So

    low(p) mid = 0,   top(p) mid = mid,   low far = low top = 0,   off top = top,   off = mid + far,   far <= top,
    mid^2 + far^2 <= 1,   mid^2 + far^2 + low^2 >= 1/2,   y + low(y)^2 >= 1/2.

(The last but one: where `low < 1` we have `mid = 1 - far`.)

## 1. Copies are free

Let `l_0` be such that every `d_oo(s)`, `s in S`, is a word of length at most `l_0` in `S`, and `K = (l_0^2+1)|S|`.

**Lemma 1.** Let `F` be a finite set of rooms. There are averages `Lambda_i` (`i in F`) of finitely many words in elements of `A`, and a constant `C'`, such that for all `v in X`

- (a) `sum_(i in F) E_i(Lambda_i v)^2 <= K E(v)^2 + o(1)|v|^2`;
- (b) `|Lambda_i v| <= |v|` and `|Lambda_i v - v| <= C' E(v) + o(1)|v|`.

(`Lambda_i` and `C'` depend on `F`, but not on `v` or on the term of the sequence; `K` depends only on `S` and `d_oo`.)

*Proof.* (b) holds for all averages of finitely many words in elements of `A`. *An identity.* For every `s in A` there are finitely many `u_j, v_j, h_j in P` with `1 - s = sum_j (u_j - v_j)(1 - h_j)` in the group ring of `P`. For a commutator put `w = g^-1 h^-1`; then `1 - g h g^-1 h^-1 = (hg - gh)w = (1-h)(1-g)w - (1-g)(1-h)w`, and `(1-h)(1-g)w = (w - hw)(1 - w^-1 g w)`, similarly for the other term. For products use `1 - ab = (1-a) + a(1-b)`. As `A <= [P,P]`, this gives all `s`. Fix such an identity for each `s in S`, and let `U` be the finite set of all `u_j, v_j` that occur (and 1, so that it is not empty).

*Homomorphisms.* For `k in N` the map `d'_k(b) = d_oo(b) d_k(b)^-1` is a homomorphism `P -> A`, by (C1), its image commutes with `d_k(P)`, and `d_oo(b) = d_k(b) d'_k(b)`.

*The averages.* For `i in F` let `O_i` be the set of all `d_k(u)` (`k in F`, `k != i`, `u in U`) and all `d'_i(u)` (`u in U`), with their inverses. It is a finite symmetric subset of `A` that commutes with `d_i(P)`. Each `r in O_i` acts by its own matrix. Let `M_i` be the average of `(1+r)/2` over `r in O_i`; it is self-adjoint with eigenvalues in `[0,1]`. Let `Lambda_i = M_i^q`.

*Forgetting.* `|(1-r)v|^2 = 2 Re<v,(1-r)v>` for `r in O_i`, so `<v,(1-M_i)v>` is the average of `|(1-r)v|^2/4` over `O_i`. So `|(1-r)Lambda_i v|^2 <= 4|O_i| <v, M_i^(2q)(1-M_i)v> <= (2|O_i|/q)|v|^2`, since `2q s^(2q)(1-s) <= 1` on `[0,1]`. Put `kappa = sqrt(2 max|O_i|/q)`. Taking adjoints, `|Lambda_i(1-r)v| <= kappa|v|`, and so `|Lambda_i(u'-v')w| <= 2 kappa|w|` for `u', v' in O_i`.

*Now let `s in S`,* and let `s'` be `d_k(s)` with `k in F`, `k != i`, or `d'_i(s)`. Apply `d_k` or `d'_i` to the identity for `s`. So `1 - s' = sum_j (u'_j - v'_j)(1 - h'_j)` with `u'_j, v'_j in O_i` and `h'_j in A`, and

    (*)   |Lambda_i(1-s')w| <= 2 kappa sum_j |(1-h'_j)w| + o(1)|w|.

`C` stands for constants that may depend on `F`, but not on `q`. Put `u = (1 - d_oo(s))v` and `y_i = (1-s_i)Lambda_i v`. As `O_i` commutes with `s_i`, `y_i = Lambda_i(1-s_i)v + o(1)|v|`. So `|y_i| <= C E(v) + o(1)|v|`, and `|u| <= l_0 E(v) + o(1)|v|`.

- `|y_i - Lambda_i u| <= C kappa E(v) + o(1)|v|`. For `1 - d_oo(s) = (1-s_i) + s_i(1-d'_i(s))`, `s_i` commutes with `Lambda_i` up to `o(1)`, and `|Lambda_i(1-d'_i(s))v| <= C kappa E(v) + o(1)|v|` by (*).
- `|Lambda_k y_i| <= C kappa E(v) + o(1)|v|` for `k != i` in `F`. Use (*) in room `k` with `s' = s_i`, `w = Lambda_i v`; there `h'_j = d_i(h_j)` commutes with `O_i`, so `(1-h'_j)Lambda_i v = Lambda_i(1-h'_j)v + o(1)|v|`.

So, up to errors of size `C kappa E(v)^2 + o(1)|v|^2`: for `i != k`, `<y_i,y_k> ~ <y_i,Lambda_k u> = <Lambda_k y_i,u> ~ 0`; and `Re<y_i,u> ~ <Lambda_i u,u> >= |Lambda_i u|^2 ~ |y_i|^2`. Hence `0 <= |u - sum_i y_i|^2 <= |u|^2 - sum_i |y_i|^2 + C kappa E(v)^2 + o(1)|v|^2`. Choose `q` so large that `C kappa <= 1`. Then `sum_i |y_i|^2 <= (l_0^2+1)E(v)^2 + o(1)|v|^2`. Add up over `s in S`. QED

## 2. Quiet matrices

For `v in X` let

    Q(v) = E(v)^2 + 500^2 |low(h) v|^2.

This is a quadratic form on `X`. For `l > 0` let `V` be spanned by its eigenvectors with eigenvalue at most `l`, and `D = dim V`. So `Q(v) <= l|v|^2` for `v in V`, and `Q(v) >= l|v|^2` for all `v` perpendicular to `V`.

*The choices.* Let `F` be a set of `n >= 400000(K+1)` rooms, and `k(1), k(2)` two other rooms. Take the averages `Lambda_i` (`i in F`) of Lemma 1. Then choose `l` in `(0,1]` so small that at late terms, for all `v in V`,

    (1)   |Lambda_i v - v|, |z_(k(1)) v - v|, |z_(k(2)) v - v|  are at most |v|/100,   and   |v| <= 2|(c^ - 1)v|.

This is possible: `E(v)^2 <= l|v|^2` and `|low(h)v|^2 <= l|v|^2/500^2` for `v in V`; `z_(k(1))` and `z_(k(2))` are in `A`; and `|(c^ - 1)v|^2 + |low(h)v|^2 >= |v|^2/2`, because `y + low(y)^2 >= 1/2`.

**Step 1. At late terms `D >= 1`.** Let `y = ||h||`, so `y >= delta_0^2`. If `y <= 9/10`, then `||p(h)|| >= (31/10) y`, as `p(y') >= (31/10)y'` for `y' <= 9/10`; but `||p(h)|| = ||h|| + o(1)`, because `tau^` carries one to the other. So `y > 9/10` at late terms, and `v = top(h)`, a matrix in `X`, is not 0. We show that `Q(v) <= o(1)|v|^2`; then `D >= 1`.

First, `low(h)v = 0`. Second, `|off(h)| <= 3|v|` at late terms: `off = mid + far`, `|far(h)| <= |top(h)|`, and

    tau^ mid(h) = tau^ top(p(h)) mid(h) = top(h) tau^ mid(h) + o(1) mid(h),

so `|mid(h)| <= |top(h)| + o(1)|mid(h)|`. Third, `v = v off(h)`. So for `s in S`

    s^ v - v s^ = (s^ v - v s^) off(h) + v (s^ off(h) - off(h) s^),

and the length of this is at most `o(1)|off(h)| + o(1)|v| = o(1)|v|`. (The point of `off` is that the error is a multiple of `|v|`, which can be tiny compared with the length of the matrix 1.)

**Step 2. In some room most of `V` is much quieter.** By Lemma 1(a), at late terms `sum_(i in F) E_i(Lambda_i v)^2 <= (K+1) l |v|^2` for `v in V`. So for some `i in F` the quadratic form `v -> E_i(Lambda_i v)^2` on `V` has trace at most `(K+1) l D/n <= (l/100000)(D/4)`. Fewer than `D/4` of its eigenvalues are larger than `l/100000`. So there is a subspace `V_1` of `V` with `dim V_1 > (3/4)D` and

    (2)   E_i(Lambda_i v)^2 <= (l/100000)|v|^2   for v in V_1.

**Step 3. Two switches make three out of one.** For `v_0, v_1, v_2 in V_1` let

    u = Lambda_i v_0 + x^_(k(1)) Lambda_i v_1 + x^_(k(2)) Lambda_i v_2,     w = g_i^-1 u,

where the matrices `x^` are factors on the left. At late terms

    (3)   |v_0| + |v_1| + |v_2| <= 34|u|,     and     (4)   E(w)^2 + |low(h)w|^2 <= (l/3)|w|^2 .

*Proof of (3).* Let `N = |v_0| + |v_1| + |v_2|`, `y_j = Lambda_i v_j`, `z = z_(k(1))`, `x = x_(k(1))` and `x' = x_(k(2))`. By (1), `|y_j - v_j| <= |v_j|/100`, and `z` moves `y_j` by at most `3|v_j|/100`. By (C3), `z` commutes with `x'`; so it moves `x'^ y_2` by at most `(3/100 + o(1))|v_2|`. So it moves `x^ y_1 = u - y_0 - x'^ y_2` by at most `2|u| + (3/100)(|v_0| + |v_2|) + o(1)N`. On the other hand `zx = xcz`, and so

    z(x^ y_1) - x^ y_1 = x^ ( (c^ - 1)y_1 + c^(z y_1 - y_1) ) + o(1)|v_1| .

So `|(c^ - 1)y_1| <= 2|u| + (3/100)N + o(1)N`. By (1), `|v_1| <= 2|(c^ - 1)v_1| <= 2|(c^ - 1)y_1| + (4/100)|v_1|`. Together, `|v_1| <= 4|u| + (12/100)N` at late terms. In the same way `|v_2| <= 4|u| + (12/100)N`. And `|v_0| <= |y_0| + |v_0|/100 <= |u| + |v_1| + |v_2| + N/100`. So `N <= |u| + 2(8|u| + (24/100)N) + N/100 = 17|u| + (49/100)N`.

*Proof of (4).* `s g_i^-1 = g_i^-1 s_i`, so `E(w) = E_i(u) + o(1)|u|`. As `s_i` commutes with both switches, `E_i(u) <= sum_j E_i(y_j) + o(1)|u|`, and by (2) and (3) this is at most `sqrt(l/100000) 34|u| + o(1)|u|`. And `low(h)` commutes up to `o(1)` with `g_i^`, with both switches and with `Lambda_i`. So `|low(h)w| <= sum_j |low(h)v_j| + o(1)|u| <= (sqrt(l)/500) 34|u| + o(1)|u|`. As `34^2/100000 + 34^2/500^2 < 1/3`, this proves (4).

By (3) the matrices `w` form a space `W` of dimension `3 dim V_1 > (9/4)D`.

**Step 4. Two pieces are enough.** *At late terms a matrix `w` with (4) is 0 if both `tau(mid(h)w)` and `far(h)w` are perpendicular to `V`.*

Let `a = mid(h)w` and `b = far(h)w`. Then `low(h)b = 0`, and

    low(h) tau(a) = tau( low(p(h)) mid(h) w ) + o(1)|w| = o(1)|w| .

So by the choice of `V`, and as `t` commutes with `A`,

    l|a|^2 = l|tau a|^2 <= Q(tau a) = E(a)^2 + o(1)|w|^2     and     l|b|^2 <= Q(b) = E(b)^2 .

As `mid(h)` and `far(h)` commute with every `s in S` up to `o(1)`, and `mid^2 + far^2 <= 1`, we have `E(a)^2 + E(b)^2 <= E(w)^2 + o(1)|w|^2`. And `|a|^2 + |b|^2 + |low(h)w|^2 >= |w|^2/2`. So, as `l <= 1`,

    (l/2)|w|^2 <= E(w)^2 + |low(h)w|^2 + o(1)|w|^2 <= (l/3 + o(1))|w|^2 ,

and `w = 0` at late terms.

**The end.** Take a late term. The condition in Step 4 is that `2D` linear functions of `w` are 0. The space `W` has more than `(9/4)D >= 2D` dimensions. So some `w != 0` in `W` satisfies it, against Step 4. This contradiction proves the theorem. QED

*Where finite size is used:* the number `D` is finite.

*What `t` is for.* The quiet matrices `w` of Step 3 can have a part where `h` is between `1/4` and `9/10`, neither near 0 nor far from it. The element `tau` carries this part to where `h` is large. This costs a second set of `D` conditions, and `2 < 9/4`.

## 3. If c has finite order

Let `c` have finite order `r`, let it commute with `A`, all `g_k` and all `x_k`, and assume (C1)-(C3), but not (C4). Suppose again that `||c^ - 1||` does not tend to 0. We may assume `(c^)^r = 1`, and, for a subsequence, that one fixed root of unity `omega != 1` is an eigenvalue of `c^`, with eigenprojection `e_0 != 0`. As `e_0` is a polynomial in `c^`, it commutes up to `o(1)` in norm with `A`, `g_k` and `x_k`. Repeat the proof with `1 - e_0` in place of `low(h)`, that is, with `Q(v) = E(v)^2 + C_0^2 |(1-e_0)v|^2`. In (1) we now ask for `|v| <= (2/|1-omega|) |(c^ - 1)v|`; this holds for small `l`, since `|(c^ - 1)v| >= |1-omega| |e_0 v| - 2|(1-e_0)v|`. So 1/100, 34, 500 and the bound for `n` are replaced by constants that depend on `|1-omega|`, chosen in this order.

- *Step 1.* Take `v = e_0`. As `e_0 = e_0 e_0`, `s^ e_0 - e_0 s^ = (s^ e_0 - e_0 s^)e_0 + e_0(s^ e_0 - e_0 s^)`, so its length is `o(1)|e_0|`. And `(1-e_0)e_0 = 0`. So `D >= 1`.
- *Steps 2 and 3* give a space of more than `(9/4)D` matrices `w` with `E(w)^2 + |(1-e_0)w|^2 <= (l/3)|w|^2`.
- *Step 4* needs only one piece: if `e_0 w` is perpendicular to `V`, then `l|e_0 w|^2 <= Q(e_0 w) <= E(w)^2 + o(1)|w|^2 <= (l/3 + o(1))|w|^2`, but `|e_0 w|^2 >= (1 - l/3)|w|^2`; so `w = 0`.

These are `D < (9/4)D` conditions, a contradiction. QED

Here one switch would be enough, since `2(3/4)D > D`. The second switch pays for the letter `t`.
