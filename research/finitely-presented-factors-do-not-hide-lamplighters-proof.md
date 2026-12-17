---
rg: 2
id: finitely-presented-factors-do-not-hide-lamplighters-proof
kind: route
title: Each coordinate with an address follows one single factor; it cannot be the extra factor, so the coordinates with addresses are matched in pairs, and what is left over is matched too
target: finitely-presented-factors-do-not-hide-lamplighters
requires:
  - holes-with-addresses-make-a-group-prime
artifacts: []
---
Lemma 2 is the main lemma in `holes-with-addresses-make-a-group-prime-proof`: *let the holes of `G` have addresses, and let `u_l: G -> X_l` and `Φ: X_1 x ... x X_r -> G` be coarsely Lipschitz with `Φ(u_1(x),...,u_r(x))` close to `x`. Then there is a `D`, which depends only on `G`, `r` and the constants, such that for every `g` there is an `l` with `d(Φ(p),g) <= D` for all `p` with `p_l = u_l(g)`.*

## Proof of the theorem

Let `P = P_0 x P_1 x ... x P_m` with `P_0 = X`, `P_i = G_i`, and `Q = Q_0 x Q_1 x ... x Q_n` with `Q_0 = Y`, `Q_j = G'_j`. Let `H: Q -> P` be a quasi-inverse of `F`. Write `F_j`, `H_i` for the coordinates.

**Step 1. For `j >= 1` there is one `l(j)` in `{0,...,m}` such that `F_j` is close to a function `f_j` of `p_(l(j))` alone.** This is the argument for part 3 on the page of the lemma. For `q in Q` let `ι: G'_j -> Q` put its argument at the place `j` of `q`. Apply Lemma 2 to `u_l = H_l ι` and `Φ = F_j`. Here `F_j(H(ι(b)))` is close to `b`, and the constants do not depend on `q`. For `b = q_j` we get an `l` with `d(F_j(p),q_j) <= D` for all `p` with `p_l = H_l(q)`. Take `q = F(p^0)`. As `H(F(p^0))` is close to `p^0`, we have, with a larger `D`: for every `p^0` there is an `l` such that `d(F_j(p),F_j(p^0)) <= D` whenever `p_l = p^0_l`. If two points `p^0`, `p^1` have different `l`, there is a `p` that agrees with each of them at its place `l`, so `d(F_j(p^0),F_j(p^1)) <= 2D`. As the image of `F_j` is unbounded, one `l` serves for all points: any two points have a third one whose value is farther than `2D` from both of theirs. Let `f_j(t) = F_j(p)` for the point `p` with `t` at the place `l(j)` and 1 at all others. It is coarsely Lipschitz.

**Step 2. `l(j)` is not 0.** Otherwise `F_j` is close to `f_j(x)`. Let `ι: G'_j -> Q` be the inclusion at 1. Then `f_j(H_0(ι(b)))` is close to `F_j(H(ι(b)))`, and so to `b`. So `G'_j` would be a coarse retract of `X`, by `H_0 ι` and `f_j`. This is excluded.

**Step 3. The matching.** In the same way, for `i >= 1`, `H_i` is close to a function `h_i` of `q_(k(i))` with `k(i) >= 1`, because `G_i` is no coarse retract of `Y`. So `f_(k(i))` and `h_(l(j))` make sense. So for `p in P` and `i >= 1`

    p_i   is close to   H_i(F(p)),   to h_i(F_(k(i))(p)),   and to h_i(f_(k(i))(p_(l(k(i))))).

If `l(k(i)) != i`, move `p_i` alone: the last expression does not change, but `p_i` can go arbitrarily far, as `G_i` is infinite. So `l(k(i)) = i`, and `h_i f_(k(i))` is close to the identity of `G_i`. In the same way `k(l(j)) = j`, and `f_j h_(l(j))` is close to the identity of `G'_j`. So `k` and `l` are inverse bijections between `{1,...,m}` and `{1,...,n}`, and the `f_j` are quasi-isometries `G_(l(j)) -> G'_j`.

**Step 4. The rest.** Let `c_j = f_j(1)` and `c = (c_1,...,c_n)`. For `x in X` let `α(x) = F_0(x,1,...,1)`. By step 1 `F(x,1,...,1)` is close to `(α(x),c)`. For `y in Y` let `β(y) = H_0(y,c)`. The coordinate `H_i(y,c)` is close to `h_i(c_(k(i))) = h_i(f_(k(i))(1))`, and so to 1. So `H(y,c)` is close to `(β(y),1,...,1)`. Hence `(x,1,...,1)`, which is close to `H(F(x,1,...,1))`, is close to `H(α(x),c)` and to `(β(α(x)),1,...,1)`. So `βα` is close to the identity. In the same way `(y,c)` is close to `F(H(y,c))`, to `F(β(y),1,...,1)` and to `(α(β(y)),c)`. So `αβ` is close to the identity. Both maps are coarsely Lipschitz. So `X` and `Y` are quasi-isometric. ∎

**Addition (proof by strike-1).** Write `f(g)` for the point with the coordinates `f_j(g_(l(j)))`. By step 1 `F(x,g)` is close to `(φ_g(x),f(g))`, with a bound that does not depend on `x` or `g`. So the distance of `φ_g(x)` and `φ_g(x')` is the distance of `F(x,g)` and `F(x',g)` up to a bounded error, and the two inequalities for `φ_g` follow from those for `F`. Every `y in Y` is near the image: let `x' = H_0(y,f(g))`. By step 3 the other coordinates of `H(y,f(g))` are close to `g`. So `F(x',g)` is close to `F(H(y,f(g)))`, so to `(y,f(g))`, and `φ_g(x')` is close to `y`. ∎

The proof also covers `m = 0` or `n = 0`: if `m = 0` and `n >= 1`, step 1 gives `l(1) = 0`, which step 2 excludes.

## Proof without a condition

Let `F: G x X -> G' x Y` be a quasi-isometry with quasi-inverse `H`. By step 1 the coordinate of `F` in `G'` is close to `φ(g)` or to `φ(x)`, and that of `H` in `G` is close to `ψ(g')` or to `ψ(y)`. *It cannot be `φ(g)` and `ψ(y)`:* then the first coordinate of `F(H(g',y))` would be close to `φ(ψ(y))`, but it is close to `g'`, which does not depend on `y`. In the same way it cannot be `φ(x)` and `ψ(g')`.

If it is `φ(g)` and `ψ(g')`, then `φ` and `ψ` are quasi-inverse to each other, `F` maps `{1} x X` into a bounded neighbourhood of `{φ(1)} x Y`, and `H` maps this set into one of `{1} x X`. So `G`, `G'` are quasi-isometric and `X`, `Y` are.

If it is `φ(x)` and `ψ(y)`, let `X' = {x : |φ(x)| <= c}` and `Y' = {y : |ψ(y)| <= c}` for a large constant `c`. The second case in the proof of part 4 on the page of the lemma applies word for word, with `G'` in place of `G` where the target is meant: `Y` is quasi-isometric to `G x X'`, `X` to `G' x Y'`, and `X'` to `Y'`. Put `W = X'`. ∎

## Finitely presented groups have no such retracts

Let the holes of `G` have addresses in dimension `k` over `R`, with `s_0` as in the definition. Let `X` be of type `FP_(k+1)` over `R`, and suppose that `i: G -> X` and `r: X -> G` are coarsely Lipschitz with `ri` close to the identity. Let `z` be a `k`-cycle of `T_(s_0)(G)`. Then `i_*z` is a `k`-cycle of `T_s(X)` for an `s` that does not depend on `z`. By Brown's criterion it is a boundary in `T_t(X)` for a `t` that does not depend on `z`. So `r_*i_*z` is a boundary in `G` at a scale that does not depend on `z`, and by (Prism) so is `z`. So every address at a large enough scale is 0 on all `k`-cycles of `T_(s_0)(G)`. This contradicts the definition. ∎

(That finiteness properties pass to coarse retracts is a theorem of J. Alonso.) Finitely presented groups are of type `FP_2` over every ring.

## The consequences

By part 7 on the page of the lemma the holes of `A wr K` have addresses in dimension 1, for `A` finite and nontrivial and `K` infinite and finitely generated.

**1 and 2.** By the theorem a quasi-isometry gives `m = n` and quasi-isometries `X -> Y` and `A_i wr Z -> B_i wr Z`, after a change of the order. By Eskin, Fisher and Whyte ([arXiv:0706.0940](https://arxiv.org/abs/0706.0940), Theorem 1.2) `A wr Z` and `B wr Z` are quasi-isometric if and only if `|A|` and `|B|` are powers of a common number. The other direction is clear: take products of quasi-isometries. For 2 let `X = Z^a` and `Y = Z^b`; these are quasi-isometric only if `a = b`, because of their growth.

**3.** In `E wr_K (M x K)` the group `M x K` permutes the lamps by its action on `K`, in which `M` does nothing. So the group is `M x (E wr K)`. Now apply the theorem with `m = n = 1`. The other direction is clear. ∎
