---
rg: 2
id: nonhyperlinear-by-copies-of-a-perfect-group-proof
kind: route
title: "Perfectness replaces involutions: the painting of the hotel without elements of finite order"
target: nonhyperlinear-by-copies-of-a-perfect-group
requires: []
---

[L] is `notes/short-proof/lamps.tex` of this repository at commit 4837c727375eb87c54d4830ec8486f00a7e960e4; section names refer to it.
The statement and the hypotheses (H1)-(H4) are those of the claim. The plan is that of [L]; every step in which the hypotheses differ is written out.

**Consequences of the hypotheses.**

1. `A_j` commutes with `A_k` for `j != k`. Indeed `a_o` commutes with `b_k in A`; conjugate by `p_j`, which commutes with `b_k`.
2. For `k in N` the map `a -> a_(k) := a_oo a_k^-1` is a homomorphism `A -> A`:
   `a_oo b_oo b_k^-1 a_k^-1 = a_oo a_k^-1 b_oo b_k^-1`, as `b_(k)` commutes with `a_k`. Its image commutes with `A_k`, and
   `a_oo = a_k a_(k)`.
3. Put `x_k = p_k x p_k^-1`. Then `z_k x_k = c x_k z_k`, and `a_j` commutes with `x_k` for `a in A`, `j != k`
   (`a_j in A` commutes with `p_k` and with `x`).
4. `a sigma p_k^-1 = sigma p_k^-1 a_k` for all `a in A`.

**Models.** As in [L], `|m|^2 = tau(m* m)` with the normalized trace `tau`. A model is a sequence of maps
`g -> g^` into unitary `d x d` matrices (`d` may vary) with `|g^ h^ - (gh)^| -> 0` for all `g, h`. We may assume `1^ = 1` and
`(g^-1)^ = (g^)*`; for elements with `g^2 = 1` this is the rounding in [L], Detail B.

*If `G` is hyperlinear, it has a model with `c^ -> lambda` and `(sigma^2)^ -> mu` for complex numbers of absolute value one with
`lambda != 1`.* For let `G` be a subgroup of the unitary group of a tracial ultraproduct `R` of matrix algebras. The commuting unitaries `c, sigma^2` have a joint spectral measure on the torus; as `c != 1`, its support
contains a point `(lambda, mu)` with `lambda != 1`. For every small `delta` there is a spectral projection `e != 0` of the pair,
belonging to a disc of radius `delta` around this point. It commutes with `G`. So `g -> g e` is a homomorphism into
the unitary group of `eRe`, again a tracial ultraproduct of matrix algebras, and `c e`, `sigma^2 e` are within `delta` of `lambda e`, `mu e` in
operator norm. Let `delta -> 0` and take a diagonal sequence.

*From now on fix such a model.* We show `lambda = 1`, a contradiction. Conventions of [L]: a *list* is a finite
family of matrices, `|Z|^2` the sum of the squares; full, bounded, symmetric lists, mixtures, products, rotations, pieces and the
score `m_X(D)` are as in [L]. `gZ` is the list of all `g^ m g^^-1`, `m in Z`. The number `o(1)` tends to 0 along the model;
it may depend on finitely many elements of `G` and on constants chosen before (such as `F` and `q` below), but never on the list. Rule (7) of [L]: an identity between finite linear combinations of elements of `G` may be applied to
bounded lists, up to `o(1)`. Let `S` be a finite symmetric generating set of `A`, and `E(Z)^2 = sum_(s in S) |sZ - Z|^2`,
`E_i(Z)^2 = sum_(s in S) |s_i Z - Z|^2`. If `a in A` is a word of length `l` in `S`, then `|aZ - Z| <= l E(Z) + o(1)` for bounded `Z`.

**Lemma 2 (perfect groups).** For every `s in A` there are finitely many `u_j, v_j, h_j in A` with
`1 - s = sum_j (u_j - v_j)(1 - h_j)` in the group ring `Z[A]`.

*Proof.* With `w = g^-1 h^-1` we have `1 - [g,h] = (hg - gh) w = (1-h)(1-g) w - (1-g)(1-h) w`, and
`(1-h)(1-g) w = (w - hw)(1 - w^-1 g w)`; the same for the other term. For products use `1 - ab = (1-a) + a(1-b)`.
As `A` is perfect, every `s` is a product of commutators. QED

(This is the statement that the augmentation ideal of a perfect group is its own square. For an element with `r^2 = 1` one has
`1 - r = (1-r)^2/2`; this is what [L] uses.)

**Lemma 3 (copies are free).** There is a number `K` such that for every finite set `F` of rooms there are averages
`Lambda_i` (`i in F`) of finitely many elements of `A` with

    sum_(i in F) E_i(Lambda_i Z)^2 <= K E(Z)^2 + o(1)      for all bounded lists Z.

*Proof.* Let `l` be such that each `s_oo`, `s in S`, is a word of length at most `l` in `S`, and `K = (l^2+1)|S|`. Fix `F`.
Note `E(Z) <= 2 sqrt(|S|)` for bounded `Z`. For each `s in S` fix an identity as in Lemma 2. Let `U` be the finite set of all `u_j, v_j` that occur, for all `s in S`.
For `i in F` let `O_i` be the set of all `u_k` (`k in F`, `k != i`) and all `u_(i)`, for `u in U`, together with their inverses.
So `O_i` is a finite symmetric subset of `A`, and it commutes with `A_i` (consequences 1 and 2).

Each `r in O_i` acts on lists of a given length as a unitary map, by conjugation with its own matrix `r^`, and `r^-1` acts as its inverse. Let
`M_i` be the average of `(1+r)/2`, `r in O_i`. It is self-adjoint, with eigenvalues in `[0,1]`. Let `Lambda_i = M_i^q`; the
number `q` is chosen at the end, before the term of the model.

*Forgetting.* For a list `v` and `r in O_i`: `|(1-r)v|^2 = 2 Re<v,(1-r)v>`, so `<v,(1-M_i)v>` is the average over `r` of
`|(1-r)v|^2/4`, and `|(1-r)v|^2 <= 4|O_i| <v,(1-M_i)v>`. With `Lambda_i v` in the place of `v`:
`|(1-r) Lambda_i v|^2 <= 4|O_i| <v, M_i^(2q)(1-M_i) v> <= (2|O_i|/q)|v|^2`, since `2q t^(2q)(1-t) <= 1` on `[0,1]`. Put
`kappa = sqrt(2 max|O_i| / q)`. Taking adjoints (`O_i` is symmetric), `|Lambda_i (1-r) v| <= kappa |v|` for `r in O_i`, and so
`|Lambda_i (u' - v') w| <= 2 kappa |w|` for all `u', v' in O_i` and all lists `w`.

Let `s in S`, and let `s'` be `s_k` with `k in F`, `k != i`, or `s_(i)`. As `a -> a_k` and `a -> a_(i)` are homomorphisms, the
identity for `s` holds with primes: `1 - s' = sum_j (u'_j - v'_j)(1 - h'_j)`, with `u'_j, v'_j in O_i`. So for bounded `w`

    (*)   |Lambda_i (1-s') w| <= 2 kappa sum_j |(1-h'_j) w| + o(1).

Below, `C` stands for constants that may depend on `F`, `S` and the chosen identities, but not on `q`, `Z` or the model.

*Pythagoras.* Fix `s in S`; put `u = (1-s_oo) Z`, `y_i = (1-s_i) Lambda_i Z`. As `O_i` commutes with `A_i`,
`y_i = Lambda_i (1-s_i) Z + o(1)`. So `|u|, |y_i| <= C E(Z) + o(1)`, and more precisely `|u| <= l E(Z) + o(1)`.

- `|y_i - Lambda_i u| <= C kappa E(Z) + o(1)`: we have `s_oo = s_i s_(i)`, so `1 - s_oo = (1-s_i) + s_i (1-s_(i))`; `s_i`
  commutes with `Lambda_i` up to `o(1)`, and `|Lambda_i (1-s_(i)) Z| <= 2 kappa sum_j |(1-(h_j)_(i)) Z| + o(1) <= C kappa E(Z) + o(1)`
  by (*).
- `|Lambda_k y_i| <= C kappa E(Z) + o(1)` for `k != i` in `F`: apply (*) for the room `k`, with `s' = s_i` and `w = Lambda_i Z`, and note
  `(1-(h_j)_i) Lambda_i Z = Lambda_i (1-(h_j)_i) Z + o(1)`, whose length is at most `C E(Z) + o(1)`.

Hence, with errors at most `C kappa E(Z)^2 + o(1)`: for `i != k`, `<y_i,y_k> ~ <y_i, Lambda_k u> = <Lambda_k y_i, u> ~ 0`; and
`Re<y_i,u> ~ <Lambda_i u, u> >= |Lambda_i u|^2 ~ |y_i|^2`, as the eigenvalues of `Lambda_i` are in `[0,1]`. So

    0 <= |u - sum_i y_i|^2 <= |u|^2 - sum_i |y_i|^2 + C kappa E(Z)^2 + o(1).

Choose `q` with `C kappa <= 1`. Then `sum_i |y_i|^2 <= (l^2+1) E(Z)^2 + o(1)`. Add up over `s in S`. QED

**The painting.** Let `eta = 10^-6`, `n >= 18K/eta`; choose `n + 100` different rooms, called `1,...,n+100`, and let `F = {1,...,n}`. Let
`CC` be the convex compact set of full symmetric lists up to rotation ([L], Detail C). Let `Q` be the mixture, with equal
probabilities, of the 200 matrices `x_j^` and `(x_j^)*`, `n < j <= n+100`. For `Y in CC` let `H(Y)` be the mixture of
`QYYY` and `YYYQ` with equal probabilities; `H(Y) in CC`, since `Q` is symmetric. For `X in CC` and `i <= n` let `X_i = (Lambda_i X)^+`
([L], Lemma "fill"), `Y_i` the mixture of all `p_j X_i`, `j <= n`, `j != i`, and

    V_i(X) = sigma p_i^-1 H(Y_i),      V(X) = the mixture of V_1(X),...,V_n(X),   all with equal probabilities.

`V` is a continuous map from `CC` to itself, so by Brouwer it has a fixed point `X` at each term of the model. *Then `E(X) -> 0`:* let `s in S`.
By consequence 4, `s` moves `V_i(X)` as much as `s_i` moves `H(Y_i)`, up to `o(1)`. Now `s_i` commutes with `p_j` for `j != i`, and with
`x_j` for `j > n`. So it moves `H(Y_i)` by at most `3|s_i X_i - X_i| + o(1) <= (3/sqrt(eta)) |s_i Lambda_i X - Lambda_i X| + o(1)`.
Therefore, by Lemma 3, `E(X)^2 = av_i E(V_i(X))^2 <= (9/(eta n)) sum_i E_i(Lambda_i X)^2 + o(1) <= E(X)^2/2 + o(1)`.

**Hidden switches.** Proposition "Hidden switches are noticed" of [L] is needed in this form. *Let `Y` be a full symmetric
list, `x_1..x_r` and `w_1..w_r` unitary matrices, `|lambda| = 1`, `lambda != 1`, and for all `alpha` and all `beta != alpha`*

    |w_alpha Y w_alpha^-1 - Y| <= eps,   |w_alpha x_alpha - lambda x_alpha w_alpha| <= eps,   |w_alpha x_beta - x_beta w_alpha| <= eps.

*Let `Q` be the mixture of all `x_alpha` and `x_alpha*` (`2r` matrices), and `H` the mixture of `QYYY` and `YYYQ`. Then
`m_Y(H) >= 9/16 - 1/r - 10 eps/|1-lambda|`.* The proof in [L] applies with these changes.

- Step 3. There are `2r` families `Psi^(alpha,+)`, `Psi^(alpha,-)`, built from `x_alpha` and `x_alpha*`. The relations for `x_alpha` pass to `x_alpha*` by taking adjoints. So conjugation by `w_alpha` multiplies
  the list `x_alpha YYYY` by `lambda` and `x_alpha* YYYY` by the conjugate of `lambda`, and fixes the lists with `beta != alpha`, all up to `5 eps`.
  So for `alpha != beta` and any signs, `|1-lambda| |<Psi^(alpha,.), Psi^(beta,.)>| <= 20 eps`. Every `|Psi^(alpha,.)|^2 <= 2`. So the square of the
  average of all `2r` families is at most `(1/(4r^2)) (4r * 2 + 4r^2 * 20 eps/|1-lambda|) = 2/r + 20 eps/|1-lambda|`. Hence
  `m_Y(QYYY) >= 5/8 - 2/r - 20 eps/|1-lambda|`.
- Step 4. `m_Y(YYYQ) >= m_Y(YQ) >=` the average of `m_Y(Yu)` over the `2r` matrices `u`. For a unitary `u`, `m_Y(Yu) = sum_(i,h) a_h/(a_h+a_i) |v_i u v_h|^2`,
  and `|v_i u* v_h| = |v_h u v_i|`. So `m_Y(Yu) + m_Y(Yu*) = sum_(i,h) |v_i u v_h|^2 = 1`, and the average is `1/2`.

**The end.** Take the fixed point `X`, so `E(X) -> 0`, and every element of `A` moves `X` by `o(1)`. Let `Y` be the mixture of `p_1 X,...,p_n X` and `H = H(Y)`.
Note `n >= 1/eta`, as `K >= 1`. As in [L], `Lambda_i X` is within `o(1)` of `X`, and `H(Y_i)` is within `6 sqrt(2 eta) + o(1) < 1/100` of `H`. The
proposition applies with `r = 100`, `w_j = z_j^` and `x_j^`, `n < j <= n+100`: by consequence 3 and `c^ -> lambda`, and because `z_j in A` commutes with
`p_i`, `i <= n`. So `m_Y(H) >= 9/16 - 1/100 - o(1)`.

As `(sigma^2)^` tends to a scalar, `sigma X` and `sigma^-1 X` differ by `o(1)`. So
`m_X(sigma^-1 X) = m_(sigma X)(X) = 1 - m_X(sigma X) = 1 - m_X(sigma^-1 X) + o(1)`, that is, `m_X(sigma^-1 X) = 1/2 + o(1)`.
On the other hand `sigma^-1 X = sigma^-1 V(X)` is the mixture of the `p_i^-1 H(Y_i)`, so by (c), (a), (d), (c) of [L], Section "The score",

    1/2 + o(1) = m_X(sigma^-1 X) >= av_i m_X(p_i^-1 H(Y_i)) = av_i m_(p_i X)(H(Y_i)) >= av_i m_(p_i X)(H) - 1/50
               >= m_Y(H) - 1/50 >= 9/16 - 1/100 - 1/50 - o(1) > 1/2,

a contradiction. QED
