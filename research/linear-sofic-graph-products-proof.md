---
rg: 2
id: linear-sofic-graph-products-proof
kind: route
title: Proof by free orbit patterns in tensor powers, glued by random permutations of tensor factors
target: linear-sofic-groups-closed-under-graph-products
requires: []
---

**Conventions.** `K` is a field, `rk(x) = rank(x)/n` for `x in M_n(K)`. For `x, y in GL_n(K)`: `rk(xy - 1) <= rk(x - 1) + rk(y - 1)`, and `rk(x - 1)` is invariant under conjugation and inversion. For `x in GL_n(K)`, `y in GL_m(K)`: `rk(x (x) 1 - 1) = rk(x - 1)`, where `(x)` is the tensor product, so
`rk(x (x) y - 1) <= rk(x - 1) + rk(y - 1)`. For a set `X`, `F_X` is the free group on `X`.

**Lemma 0.** (i) If `G` is K-linear sofic, then `delta(g) = 1/4` for all `g != 1` is possible in the definition. So a group is K-linear sofic if all its finitely generated subgroups are.

(ii) Let `G = F_X/L` with `X` finite. `G` is K-linear sofic if and only if there is a function `delta : F_X \ L -> (0, 1]` such that for all finite sets `U` in `F_X \ L` and `R` in `L` and all `eps > 0` there is a homomorphism `theta : F_X -> GL_n(K)`, for some `n`, with `rk(theta(r) - 1) <= eps` for `r in R` and
`rk(theta(u) - 1) >= delta(u)` for `u in U`.

*Proof.* (i) (Amplification by tensor powers, due to Arzhantseva--Paunescu over `C` and to Stolz over every field; we give a short proof.) Let `K-bar` be an algebraic closure of `K`. For `A in GL_N(K)` let `kappa(A)` be the maximum over `s in K-bar` of `dim ker(A - s)/N`. For `r >= 1` and `t in K-bar`, `t != 0`, let `a(t, r)` be `1/N` times the number of Jordan blocks of `A` with
eigenvalue `t` and size at least `r`. Then `sum a(t, r) = 1` and `a(t, r) <= kappa(A)`. For Jordan blocks `J_p(t)`, `J_q(t')` with `t, t' != 0`, in every characteristic, `dim ker(J_p(t) (x) J_q(t') - tt') = min(p, q)`, because this is the dimension of the space of `K-bar[X]`-linear maps between `K-bar[X]/(X - 1)^q` and `K-bar[X]/(X - 1)^p`. As `min(p, q)` is the number of `r >= 1` with `r <= p` and
`r <= q`, `dim ker(A (x) A - s)/N^2 = sum_(t, r) a(t, r) a(s/t, r) <= sum a(t, r)^2` by Cauchy--Schwarz. If `kappa(A) <= 1/2`, this is at most `1/2`. If `kappa = kappa(A) >= 1/2`, it is at most `kappa^2 + (1 - kappa)^2`, that is `(1 + (2 kappa - 1)^2)/2`. Now let `phi` be as in the definition on `E`, for `eps'` in place of `eps`, and let `d` be the minimum of `delta` on `E \ {1}`. The matrices
`phi(g) (+) 1_n`, `1 != g in E`, have `kappa <= 1 - d/2`. After `j` tensor squarings, `kappa <= (1 + (1 - d)^(2^j))/2`, which is at most `3/4` if `j` is large, depending only on `d`. Then `rk(. - 1) >= 1/4`. The defects are multiplied by at most `2^j`, because `rk(x (x) x - y (x) y) <= 2 rk(x - y)`; so `eps' = 2^-j eps` is enough, as `j` depends only on `E`. The last statement follows, because the constant `1/4` is the same for all subgroups.

(ii) Let `phi` be as in the definition, for some `eps' > 0` in place of `eps`, on a finite set `E` that contains `1`, the letters, their inverses, and the images of all subwords of the words in `U` and `R`. Then `rk(phi(1) - 1) <= eps'`, so `rk(phi(x^-1) - phi(x)^-1) <= 2 eps'` for letters `x`. Let `theta` agree with `phi` on the letters. By induction on the length, `rk(theta(w) - phi(w-bar))` is at most a constant
that depends only on `w`, times `eps'`. So, if `eps'` is small enough, depending on `U`, `R` and `eps`, one can take for `delta(u)` half the value of the function `delta` of `G` at the image of `u`. Conversely choose lifts `g~` of the elements of `G`, with `1~ = 1`, put `phi(g) = theta(g~)`, and use `R = {g~ h~ ((gh)~)^-1}` and `U = {g~ : g != 1}` for `g, h, gh in E`. []

## 1. Many free orbit patterns

**Lemma 1.** Let `G = F_X/L` be K-linear sofic, `X` finite, and let `Q` be a finite subset of `F_X` that maps injectively to `G`, `|Q| >= 2`. There is `c > 0` such that for every finite `R` in `L`, every `eps > 0` and every `n_0` there are `n >= n_0`, a homomorphism `theta : F_X -> GL_n(K)` with `rk(theta(r) - 1) <= eps` for `r in R`, and
vectors `z_1, ..., z_m in K^n` with `m >= cn`, such that the `m|Q|` vectors `theta(q)z_j`, `q in Q`, `j <= m`, are linearly independent.

*Proof.* Let `delta > 0` be the minimum of `delta(q^-1 q')` over `q != q'` in `Q`. By Lemma 0 (ii) there is a homomorphism `theta_0 : F_X -> GL_(n_1)(K)` with `rk(theta_0(r) - 1) <= eps'` for `r in R` and `rk(theta_0(q^-1 q') - 1) >= delta` for `q != q'`. Let `theta_1` be the direct sum of `theta_0` and the trivial representation of dimension `n_1`, and replace it
by a multiple if its dimension `N` is too small. Put `delta_1 = delta/2`. For `q != q'` and every `s in K`,

```text
(1)     rank(theta_1(q') - s theta_1(q)) = rank(theta_1(q^-1 q') - s) >= delta_1 N :
```

for `s = 1` by the choice of `theta_0`, and for `s != 1` because of the trivial summand.

*Step 1.* Let `V_0` be a subspace of `K^N` of dimension at most `delta_1 N/2`. If `N` is large enough (depending on `|Q|`, `delta_1`), there is `z in K^N` such that the images of the vectors `theta_1(q)z`, `q in Q`, in `K^N/V_0` are pairwise linearly independent. For `q != q'` let `B(q, q')` be the set of `z` for which the images of `theta_1(q)z` and `theta_1(q')z` are
dependent. If `K` is finite with `|K| = a`, then `B(q, q')` is the union of the `a + 1` subspaces where `theta_1(q)z in V_0`, or `(theta_1(q') - s theta_1(q))z in V_0` for some `s in K`. The first has codimension `N - dim V_0 >= delta_1 N/2`, and by (1) so has each of the others. So `B(q, q')` contains at most a proportion `(a + 1) a^(-delta_1 N/2)` of `K^N`, and for large `N` the sets
`B(q, q')` do not cover `K^N`. Let `K` be infinite. `B(q, q')` is the zero set of polynomials (the 2 by 2 minors). `K^N` is not a finite union of zero sets of nonzero polynomials, so it suffices that `B(q, q') != K^N`. Suppose `B(q, q') = K^N`. Let `f, g : K^N -> K^N/V_0` be the maps induced by `theta_1(q')` and `theta_1(q)`. Then `g` is onto,
its target has dimension at least 2, and `f(z)`, `g(z)` are dependent for all `z`. It is well known that then `f = sg` for some `s in K`. (If `g(z) != 0`, then `f(z) = s_z g(z)`. If `g(z)`, `g(z')` are independent, then `s_z = s_(z+z') = s_z'`; if `g(z)`, `g(z')` are dependent and not zero, compare both with a third vector. If `g(z) = 0`, take
`z', z''` with `g(z')`, `g(z'')` independent; then `f(z) = f(z + z') - f(z')` is a multiple of `g(z')`, and of `g(z'')`, so it is `0`.) So `theta_1(q') - s theta_1(q)` maps `K^N` into `V_0`, which contradicts (1).

*Step 2.* By Step 1, applied to `V_(j-1)` in place of `V_0`, choose `y_1, ..., y_t` one after the other, `t = floor(delta_1 N/(2|Q|))`, such that, with `V_j` the span of the `theta_1(q)y_i`, `q in Q`, `i <= j`, the images of the `theta_1(q)y_j`, `q in Q`, in `K^N/V_(j-1)` are pairwise independent. Here `V_0 = 0`, and `dim V_(j-1) <= (t - 1)|Q| < delta_1 N/2`.

*Step 3.* Let `l = |Q| - 1`, `theta = theta_1^((x) l)`, `n = N^l`. For `J = (j_1, ..., j_l)` in `{1, ..., t}^l` let `z_J = y_(j_1) (x) ... (x) y_(j_l)`. We claim that all `theta(q)z_J` are linearly independent. Suppose `sum c(q, J) theta(q)z_J = 0` with some coefficient not zero. Choose `J` maximal for the product order among the multi-indices with some `c(q, J) != 0`. Apply the
tensor product of the projections `K^N -> K^N/V_(j_i - 1)`, `i = 1, ..., l`. A term with multi-index `J'` goes to zero if `j'_i < j_i` for some `i`. So by maximality only the terms with `J' = J` remain: `sum_q c(q, J) u_1(q) (x) ... (x) u_l(q) = 0`, where `u_i(q)` is the image of `theta_1(q)y_(j_i)`. For each `i` the `u_i(q)`, `q in Q`, are pairwise independent. Fix `q_0 in Q` and number
the other elements `q_1, ..., q_l`. There is a linear form `f_i` with `f_i(u_i(q_i)) = 0` and `f_i(u_i(q_0)) != 0`. The form `f_1 (x) ... (x) f_l` is zero on the terms of `q_1, ..., q_l` and not on the term of `q_0`. So `c(q_0, J) = 0` for every `q_0`, a contradiction.

There are `t^l >= c n` multi-indices, with `c = (delta_1/(4|Q|))^l` for large `N`. Finally `rk(theta(r) - 1) <= l eps'`. []

## 2. The model

The tensor model below, with random permutations and with sets `S_v` that are disjoint exactly for adjacent vertices, is that of Charlesworth, de Santiago, Hayes, Jekel, Kunnawalkam Elayavalli and Nelson, *Random permutation matrix models for graph products*, Doc. Math. 30 (2025), arXiv:2404.07350, who credit the tensor scheme to
Charlesworth--Collins. They work over `C` with bounded operator norms and the 2-norm. Here Lemma 1 supplies the bases in which it works for the rank metric.

Let `Y` be a finite graph, and for every vertex `v` let `G_v = F_(X_v)/L_v` be K-linear sofic with `X_v` finite. Let `X` be the disjoint union of the `X_v`, and let `G = F_X/L` be the graph product: `L` is the normal closure of the `L_v` and of the commutators `[x, y]` with `x in F_(X_v)`, `y in F_(X_w)`, `v` and `w` adjacent.

A *non-edge* is a set `{v, w}` of two different vertices that are not adjacent. Let `S` be the disjoint union of the set of vertices and the set of non-edges. For a vertex `v` let `S_v` be the subset that consists of `v` and the non-edges that contain `v`. So `S_v` and `S_w` are disjoint if `v` and `w` are adjacent, and `{v, w} in S_v n S_w` if they are different and not adjacent.

For each `v` let `Q_v` be a finite subset of `F_(X_v)` that maps injectively to `G_v` and contains `1`, `|Q_v| >= 2` (a trivial `G_v` can be omitted from the graph product). Let `theta_v : F_(X_v) -> GL_(n_v)(K)` and `z_(v,1), ..., z_(v,m_v)`, `m_v >= c n_v`, be as in Lemma 1, for given `R_v` and `eps`, with one `c > 0` for all `v`. Let `N` be a multiple of all `n_v`; it is chosen after all `theta_v` and will be large. Put `V = (x)_(s in S) K^N`, with the
basis `e_b`, `b in B = {1, ..., N}^S`. For a vertex `v` put `B_v = {1, ..., N}^(S_v)` and `M_v = |B_v|/n_v`, an integer. The vectors `theta_v(q)z_(v,j) (x) e_i`, `q in Q_v`, `j <= m_v`, `i <= M_v`, are linearly independent in `K^(n_v) (x) K^(M_v)`. Extend them to a basis `D_v`. We write `(q, j, i)` for these elements of `D_v`. Let `tau_v : D_v -> B_v` be a bijection. It
gives a linear isomorphism `K^(n_v) (x) K^(M_v) -> (x)_(s in S_v) K^N`, and through it `F_(X_v)` acts on `(x)_(s in S_v) K^N` by `theta_v (x) 1`. Let it act trivially on the other tensor factors. This gives `rho_v : F_(X_v) -> GL(V)`, and together `rho : F_X -> GL(V)`. Then:

- `rk(rho(r) - 1) = rk(theta_v(r) - 1)` for `r in F_(X_v)`.
- If `v`, `w` are adjacent, then `rho_v` and `rho_w` act on disjoint sets of tensor factors, so their images commute.
- Hence for a fixed finite set `R` in `L`: if the `R_v` are large enough and `eps` is small enough, then `rk(rho(r) - 1)` is as small as we like for `r in R`, for every choice of the `tau_v` and of `N`. Indeed `r` is a finite product of conjugates of elements of the `L_v`, their inverses, and commutators as above.
- (2) If `x in Q_v`, `b in B` and `b|S_v = tau_v(1, j, i)`, then `rho(x)e_b = e_(b')`, where `b'` agrees with `b` outside `S_v` and `b'|S_v = tau_v(x, j, i)`.

## 3. Reduced words move many basis vectors

Let `u in F_X \ L`. Among all products `x_1 ... x_k` with `u in L x_1 ... x_k` and `x_i in F_(X_(v_i))`, choose one with `k` minimal. As `u` is not in `L`, `k >= 1`. By minimality no `x_i` is in `L_(v_i)`. Also, for `i < i'` with `v_i = v_(i')` there is `i < h < i'` with `v_h != v_i` and `v_h` not adjacent to `v_i`: otherwise take
`i < i'` with `v_i = v_(i')` and no such `h`, and `i' - i` minimal; then all `v_h` in between are adjacent to `v_i`, so modulo `L` one can move `x_(i')` next to `x_i` and multiply the two, which gives a shorter product. Put `u' = x_1 ... x_k` and take `Q_v` to contain `1` and one representative of each class
mod `L_v` among the `x_i` with `v_i = v` (if there is no such `x_i`, take `1` and a fixed element of `F_(X_v)` that is not in `L_v`); changing the `x_i` within their classes changes `u'` only by an element of `L`, so we may assume that all `x_i` with `v_i = v` are in `Q_v`.

**Lemma 2.** Let the `tau_v` be independent uniformly random bijections, and let `b in B`. If `N` is large enough (depending on `k`, `c`, `|S|`), then with probability at least `(c/4)^k` one has `rho(u')e_b = e_(b*)` with `b* in B`, `b* != b`.

*Proof.* Follow `b` under `x_k`, then `x_(k-1)`, and so on. Let `b^(k) = b`. Suppose that `rho(x_(i+1) ... x_k)e_b = e_(b^(i))` and let `v = v_i`. Call step `i` *good* if `b^(i)|S_v = tau_v(1, j, l)` for some `j`, `l` such that no element `(q, j, l)` of `D_v` with these `j`, `l` was used before in the process, and if in addition the values at all `s in S_v` of the new point
`b^(i-1)`, given by (2), so with `b^(i-1)|S_v = tau_v(x_i, j, l)`, are different from the values at `s` of all the points `b^(k), ..., b^(i)`. We show that, given that all earlier steps were good, and given everything revealed in them, step `i` is good with probability at least `c/4`.

*The point `p = b^(i)|S_v` was not revealed before as a value of `tau_v`.* The revealed values of `tau_v` are restrictions to `S_v` of earlier points. If `v` was visited before, let `i' > i` be the last such step. By the property of `u'` there is `i < h < i'` with `v_h` different from and not adjacent to `v`. Then `s = {v, v_h}` is in `S_v n S_(v_h)`, and at step `h` the value at `s` was replaced by one that had not occurred at
`s` before. After step `h` the value at `s` was either kept or replaced by another new one. So the value of `p` at `s` differs from the value at `s` of all points up to `b^(h)`, and in particular of all revealed values of `tau_v`.

So, given the history, `tau_v^-1(p)` is uniformly distributed on the elements of `D_v` that were not revealed. At most `2k` elements are revealed. There are `m_v M_v >= c|D_v|` elements `(1, j, l)`, and at most `2k` pairs `(j, l)` were used. So with probability at least `c - 2k/|D_v| >= c/2`, `tau_v^-1(p) = (1, j, l)` with a new pair `(j, l)`. Then `(x_i, j, l)` is not revealed either; it is different from
`(1, j, l)` because `x_i` is not in `L_v`. Given this, `tau_v(x_i, j, l)` is uniformly distributed on the elements of `B_v` that were not revealed, of which there are at least `|B_v| - 2k`. For `s in S_v`, at most `k` values at `s` have occurred, so the probability that the value at `s` is one of them is at most `k(|B_v|/N)/(|B_v| - 2k) <= 2k/N`. So all values at `s in S_v` are new with probability at least `1 - 2k|S|/N >= 1/2`.

So with probability at least `(c/4)^k` all steps are good. Then `b* = b^(0)` differs from `b` at all `s in S_(v_1)`. []

## 4. End of the proof

Let `A` be the set of all `b in B` with `rho(u')e_b = e_(b*)`, `b* != b`. By Lemma 2 each `b in B` is in `A` with probability at least `(c/4)^k`, so the expected number of elements of `A` is at least `(c/4)^k |B|`. Fix bijections `tau_v` for which `A` has at least that many elements. The map `b -> b*` on `A` is injective, because `rho(u')` is invertible. The vectors `e_(b*) - e_b`, `b in A`, are the edge vectors of a graph on `B` whose components are paths and cycles of length at least 2. Their span has dimension `|A|` minus the number of cycles, so at least `|A|/2`. So

```text
(3)     rk(rho(u') - 1) >= (c/4)^k / 2 =: 2 delta(u).
```

The number `c` depends only on the sets `Q_v`, so on `u`, and not on `R` and `eps`. Since `u = r u'` with `r in L` depending only on `u`, we may include `r` in `R` and take `eps` so small that `rk(rho(u) - 1) >= delta(u)`.

For a finite set `U = {u_1, ..., u_a}` in `F_X \ L` construct such a `rho_i` for each `u_i`, with `R` enlarged by the element `r_i in L` that belongs to `u_i`, and with `eps` small enough for all `i`; let `d_i` be the dimensions. Replace each `rho_i` by a multiple so that all have the same dimension, and take the direct sum. For it `rk(. - 1)` is the average of the values for the `rho_i`; so it is small on `R`, and at `u_i` it is at least `delta(u_i)/a`. This is Lemma 0 (ii) with a constant that depends on `U`. To get a
constant that does not depend on `U`, enumerate `F_X \ L = {w_1, w_2, ...}` and give the summand of `w_i` the weight proportional to `2^-i` (use multiples; for finite `U` take all `w_i` up to the largest index that occurs). Then `rk(. - 1)` at `w_i` is at least `2^-i delta(w_i)`. So `G` is K-linear sofic.

**General graph products.** A finitely generated subgroup of a graph product over an arbitrary graph lies in the subgroup generated by finitely many vertex groups, which is the graph product over a finite full subgraph, and in it in the subgroup generated by finitely generated subgroups of the vertex groups, which is their graph product by the normal form theorem (Green). So it is K-linear sofic by the above, and by Lemma 0 (i) so is the whole graph product. []
