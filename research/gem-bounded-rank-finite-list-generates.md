---
rg: 2
id: gem-bounded-rank-finite-list-generates
kind: claim
title: For a group without finite quotients, one finite list of consequences of the relations generates every finite product of simple groups of bounded rank
distinct_from:
  relator-width-bounded-by-almost-simple-quotients: that needs almost simple quotients of bounded order; this allows simple quotients of bounded Lie rank over fields of any size, in any number.
  simple-group-relator-width-in-finite-simple-targets: that bounds the width in one simple group of bounded rank; this gives one list of conjugators that works for all tuples, all fields and all products at once.
---

**Status.** Proof below, not yet reviewed. It uses results from the literature, named where they are used. A reviewer should look first at fact (1)
and compare the two citations of Breuillard--Green--Guralnick--Tao with the source.
The consequence for weak soficity alone is not new: it is contained in Theorem 4 of Nikolov--Schneider--Thom
(arXiv:1703.06092). The uniform list is what this page adds; no literature search was made for it.

## Statement

Let `X` be finite, `F` free on `X`, `D` a normal subgroup of `F`, and suppose `G = F/D` has no nontrivial finite
quotient. Write `D` as the union of finite sets `E_0, E_1, ...` such that `E_(m+1)` contains `E_m` and all
`x^-1 e x`, `x e x^-1` with `e in E_m`, `x in X`. For a tuple `a` in a group put `T_m(a) = < e(a) : e in E_m >`.

Fix `rho` and `M`. Let `S(rho, M)` be the class of non-abelian finite simple groups that are of Lie type of rank at
most `rho`, or of order at most `M`.

**Theorem.** There is `m = m(G, rho, M)` with `T_m(a) = Q` for every finite group `Q` that is a subdirect product of
groups in `S(rho, M)`, and every tuple `a in Q^X` that generates `Q`.

The number of factors and the sizes of the fields do not matter.

**Corollary (width).** Let `G = <X | R>` be finitely presented without nontrivial finite quotients. There is `C` such
that the following holds for every finite group `Q = <a>` all of whose almost simple quotients are simple and lie in
`S(rho, M)`: each `a_x` is a product of at most `C` conjugates of elements `r(a)^(+-1)`. So `l(a_x) <= C max_r l(r(a))`
for every bi-invariant length `l` on `Q`.
*Proof.* Each of the finitely many `e in E_m` is a product of conjugates of relators. So a bounded number of conjugates
of relator values generates `Q/Q_0`. Now use (b) and (a) of `relator-width-bounded-by-almost-simple-quotients`. QED

**Not covered.** Almost simple quotients that are not simple, for instance with field automorphisms.

## Proof, step 1: one simple group

Suppose no `m` works for single groups `S in S(rho, M)`. Then for each `n` there are `S_n` and a generating tuple
`a^n` with `T_n(a^n) != S_n`, hence `T_m(a^n) != S_n` for all `m <= n`.

*Bounded order is impossible.* If the orders stay bounded on a subsequence, one pair `(S, a)` occurs infinitely often.
The group `D(a)` is normal in `S` and `S/D(a)` is a finite quotient of `G`, so `D(a) = S`. As `S` is finite,
`T_m(a) = S` for some `m`, a contradiction. So the orders tend to infinity, and we may take all `S_n` of one Lie type,
over fields `F_(q_n)` with `q_n -> infinity`. Here `q` is the larger field for twisted groups, of twist order
`d in {1,2,3}`; for Suzuki and Ree groups `F_q` is the usual field.

*The representation.* Choose `V_n` irreducible of bounded dimension `N` for the simply connected algebraic group of
this type over an uncountable algebraically closed field `k_n` that contains `F_(q_n)`: the natural module for `SL` and `Sp`, the
spin module for `B_r` (in characteristic 2 use `Sp`), a half-spin module for `D_r` (the 8-dimensional natural module
for triality), the modules of highest weight `omega_1` for `E_6` and `omega_7` for `E_7`, the adjoint module for `E_8`, the
smallest nontrivial irreducible module for `F_4` and `G_2`. Let `H_n` in `GL(V_n)` be the image, an almost simple group of
bounded complexity, and `S~_n` in `H_n` the finite quasisimple group with `S~_n / centre = S_n`. By Steinberg's description
of the irreducible modules of `S~_n`:

(1) the twists `V_n^(p^i)` with `p^i < q_n` are pairwise non-isomorphic as `S~_n`-modules.

*Why (1).* Let `lambda` be the highest weight of `V_n`, a fundamental weight. `L(mu)` is the irreducible module of highest weight `mu`, so
`V_n^(p^i) = L(p^i lambda)`. Steinberg: distinct weights in the ranges below give non-isomorphic irreducible `S~_n`-modules.
- *Untwisted.* The range is all `q`-restricted weights. The `p^i lambda` with `p^i < q` are distinct and lie in it.
- *Twisted, `q = q_0^d`.* The range is all `q_0`-restricted weights. `S~_n` is fixed by the `q_0`-Frobenius composed with a graph automorphism
  `tau` of order `d`, so on `S~_n` the twist by `q_0` replaces a weight by its image under `tau` or its inverse. So the twists `V_n^(p^i)`, `p^i < q`,
  are the `L(p^j tau^s lambda)` with `p^j < q_0` and `0 <= s < d`. They are distinct, because `lambda` has `d` different images under `tau`: `omega_1` for
  `A_r` with `r >= 2`, a half-spin weight for `D_r` with `d = 2`, `omega_1` for triality, `omega_1` for `E_6`.
- *Suzuki and Ree, `q = p^(2k+1)`.* The range is all sums of `p^i mu_i`, `0 <= i <= 2k`, with `mu_i` restricted and zero on the long simple roots. Here
  `lambda` is the fundamental weight at a short root: `Sp_4` on 4, `F_4` on 26, `G_2` on 7 dimensions. The `p^i lambda` are distinct and in the range.

Lift `a^n` to a tuple `b^n` in `S~_n`. It generates `S~_n`, because `S~_n` is perfect. If `T_m(b^n) = S~_n` then
`T_m(a^n) = S_n`. So `T_m(b^n) != S~_n` for `m <= n`.

*The limit.* Take a non-principal ultrafilter. The ultraproducts of `k_n`, `V_n`, `H_n` are an algebraically closed field `K`, an
irreducible `K`-space `V` of dimension `N` and an almost simple algebraic group `H` in `GL(V)`. Let `b` be the class of `(b^n)`,
`Gamma = <b>`, `D_m = T_m(b)`, and `D_* = D(b)`, the union of the `D_m`. It is normal in `Gamma`.

(2) *`Gamma` is Zariski dense in `H`.* Otherwise `b` lies in a proper closed subgroup of `H`. Then for almost all `n`, `b^n` and hence
`S~_n` lie in a proper closed subgroup of `H_n` of bounded complexity. But a polynomial that vanishes on `S~_n` and not on `H_n` has
degree at least `c q_n^(1/d)` (Breuillard--Green--Guralnick--Tao, arXiv:1309.1975, Proposition 5.4, all types included).

(3) *`D_*` is not central.* Otherwise the image of `Gamma` in `H/centre` is a quotient of `G`. It is finitely generated and linear, so
residually finite (Malcev), so trivial, since `G` has no finite quotients. This contradicts (2).

(4) *Some `D_m` is dense in `H`.* Let `Z_m` be the closure of `D_m`. For large `m` the identity component `Z_m^o` is one fixed group `Z`.
Since `D_(m+1)` contains the conjugates of `D_m` by all `b_x^(+-1)`, `Z` is normalized by `Gamma`, so by `H`. Hence `Z = H`, and we are
done, or `Z = 1`. In the second case all `D_m` are finite, so `D_*` is locally finite. It is normal in `Gamma` and not central, so it
is dense in `H`.
 - *Characteristic 0.* A locally finite linear group has an abelian subgroup of finite index (Jordan, Schur). Then so has its closure `H`,
   which is false.
 - *Characteristic `p`.* Let `k` be the algebraic closure of `F_p` in `K`. `D_*` is irreducible on `V`, and its traces lie in `k`. Pick
   `N^2` elements of `D_*` that form a basis of `End(V)`. Solving with the trace form shows that the `k`-span `A` of `D_*` has
   dimension `N^2`, so `A` is a copy of `M_N(k)`. `Gamma` normalizes `D_*`, so it normalizes `A`, and by Skolem--Noether `Gamma` lies in `K^* A^*`.
   So the image of `Gamma` in `PGL(V)` is a finitely generated subgroup of `PGL_N(k)`, hence finite. This contradicts (2).

(5) *The end.* Fix `m` with `D_m` dense; then `D_(m+1)` is dense too. For almost all `n` we have `n > m`, so `T_(m+1)(b^n)` is a proper
subgroup of `S~_n`. By Lemma 5.5 of the same paper, either it lies in a proper algebraic subgroup of `H_n` of bounded complexity, or a
conjugate of it lies in `H_n(F_(q'))` for a proper subfield `F_(q')` of `F_(q_n)`. The first cannot happen for almost all `n`, because then
`D_(m+1)` would lie in a proper closed subgroup of `H`. So the second happens. Whatever group the conjugating element is taken from inside
`GL(V_n)`, there is a basis of `V_n` in which `T_(m+1)(b^n)` has entries in `F_(q')`. Let `phi` raise matrix entries in this basis to the
power `q'`. It fixes `T_(m+1)(b^n)`.

Let `y` be an entry of `b^n`. For `t in T_m(b^n)` both `t` and `y^-1 t y` lie in `T_(m+1)(b^n)`, so
`phi(y)^-1 t phi(y) = phi(y^-1 t y) = y^-1 t y`. Hence `phi(y) y^-1` commutes with `T_m(b^n)`. For almost all `n` this group is irreducible on
`V_n`, since `D_m` is dense in `H` and `V` is irreducible. So `phi(y) = lambda y` with a scalar `lambda`. The elements `g` with
`phi(g) in k_n^* g` form a group, and `g -> phi(g) g^-1` is a homomorphism from it to an abelian group. It contains `b^n`, so it contains `S~_n`, and
`S~_n` is perfect. So `phi` fixes `S~_n`, and `V_n^(q')` is isomorphic to `V_n` as an `S~_n`-module, with `1 < q' < q_n`. This contradicts (1).

So some `m_1` works for all single groups in `S(rho, M)`.

## Proof, step 2: many factors at once

Let `Q = <a>` be a subdirect product of groups in `S(rho, M)`. Taking one factor for each kernel, `Q` is the full direct product of simple groups
`S_j`, where the projections `Q -> S_j` have different kernels. Let `a_j` be the image of `a` in `S_j`. Put `T = T_(m_1 + 1)(a)`. By step 1, `T`
maps onto every `S_j`.

If `T != Q`, then some two factors are linked (Goursat, P. Hall): there are `i != j` and an isomorphism `theta : S_i -> S_j` with
`theta(t_i) = t_j` for all `t in T`. For `e in E_(m_1)` and `x in X`, both `e` and `x^-1 e x` lie in `E_(m_1 + 1)`. So `theta` carries `e(a_i)` to
`e(a_j)`, and the conjugate of `e(a_i)` by `a_(i,x)` to the conjugate of `e(a_j)` by `a_(j,x)`. Hence `theta(a_(i,x)) a_(j,x)^-1` commutes with all
`e(a_j)`, `e in E_(m_1)`. These generate `S_j`, whose centre is trivial. So `theta(a_(i,x)) = a_(j,x)` for all `x`, and the two projections of `Q`
have the same kernel, a contradiction. So `T = Q`, and `m = m_1 + 1` works. QED

## Where the ladder stops

Steps (2) to (4) use that `H` has finite dimension: a growing chain of closed subgroups stops, and "no exact image in a linear group" can be used
because the limit is a linear group. For `PSL_N(q)` with `N -> infinity` both are lost. There a relator value can be a transvection, which is not
trivial but moves almost nothing. The limit is then a group with a rank distance, and nothing here says when `G` maps to one.

**A test for the next rung.** The theorem uses only that `G` is finitely generated and has no nontrivial finite quotient. There are finitely generated
infinite simple amenable groups (Juschenko--Monod). They satisfy this and are sofic. In a good model by permutations of `n` points, finitely many
relation values move few points each, so the group they generate moves few points, while a generator that is not 1 in `G` moves almost all. So no
finite list works for all finite groups there. An argument that uses only the absence of finite quotients therefore stops at this rung.

## Attempts

- *Almost simple quotients with field automorphisms.* The proof breaks at (2): the tuple no longer lies in an algebraic group of bounded
  complexity, since a field automorphism of large order is not given by polynomials of bounded degree. Replacing each generator by a word in the
  third derived subgroup of `F` with the same image in `G` moves the tuple into the simple group, but the new tuple may generate a smaller
  subgroup, again with almost simple quotients. What would revive it: a bound on how often this can happen.
