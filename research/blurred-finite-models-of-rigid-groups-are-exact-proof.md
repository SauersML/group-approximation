---
rg: 2
id: blurred-finite-models-of-rigid-groups-are-exact-proof
kind: route
title: "Each good place carries a blurred chart, rigidity makes the changes of charts exact, and the virtual points of all charts form a finite set on which the group acts"
target: blurred-finite-models-of-rigid-groups-are-exact
requires:
  - finite-asdim-groups-embed-in-qi-rigid-groups
  - torsion-free-nonsofic-hyperbolic-group
---

Section 5 of the proof of `finite-asdim-groups-embed-in-qi-rigid-groups` uses only the definition of "rigid from far away", and so do we, except in the corollary.

A map `phi` as in the definition is called a *chart* at `z` of radius `R` with constant `C`. If `phi` is a chart and `l` in `G`, then `x -> l phi(x)` is a chart too.

## 1. First facts

*Smaller radius, larger constant.* A chart of radius `R` with constant `C` gives, by restriction, a chart of any smaller radius `R_1` with any constant `C' >= 2C`: a point `y` with `d(y, phi(z)) <= R_1/C' - C'` is within `C` of some `phi(x)`, and `d(x,z) <= C(R_1/C' - C' + 2C) <= R_1`.

*Sofic implies coarsely sofic.* Take the finite graphs of a sofic approximation, in which almost every ball of radius `2R` is isomorphic to the ball in the Cayley graph. The isomorphism, restricted to the ball of radius `R`, is a chart with constant 1 (distances between points of the `R`-ball are realized in the `2R`-ball).

*Invariance.* If `q : G -> H` is a `(c,c)`-quasi-isometry and `phi` a chart for `G`, then `q phi` is a chart for `H` with the same radius and a constant `C'` that depends on `C` and `c`: the first condition is clear. For the second, let `y` in `H` with `d(y, q phi(z)) <= R/C' - C'`. There is `g` in `G` with `d(q(g), y) <= c`, and `d(g, phi(z)) <= c(R/C' - C' + 2c) <= R/C - C` for `C'` large. So `g` is within `C` of the image of `phi`, and `y` is within `cC + 2c` of the image of `q phi`.

So in the theorem 2 => 3 => 1. It remains to prove 1 => 2.

## 2. Rigidity, in the form we need

Let `L = QI(G)`. By (a) `G` is a subgroup of finite index in `L`. So `L` is finitely generated, quasi-isometric to `G`, and coarsely sofic. We show that `L` is sofic; then so is its subgroup `G`. Fix a word metric `d` on `L`, invariant under left multiplication, and `|v| = d(v,1)`.

*(2.1)* For every `c` there is `D(c)` such that for every `(c,c)`-quasi-isometry `psi : L -> L` there is `u` in `L` with `d(psi(x), ux) <= D(c)` for all `x` in `L`. If `v != 1` in `L`, then `d(vx,x)` is unbounded in `x`.

*Proof.* The inclusion `G -> L` is a quasi-isometry; let `p : L -> G` be a coarse inverse, for instance a nearest point map. For `u` in `L` choose a quasi-isometry `u~ : G -> G` in the class `u`, with constants that do not depend on `u`. This is possible because `L` is a finite union of cosets `G s_j`. We claim that `d(u~(g), ug)` is bounded for `u` in `L`, `g` in `G`. Indeed the element `w = u~(g)^(-1) u g` of `L` contains the map `x -> u~(g)^(-1) u~(gx)`, which has uniform constants and maps `1` to `1`. By "finitely many classes near 1" (Section 5 of the proof quoted above) `w` belongs to a finite set. This proves the claim.

Now let `psi` be a `(c,c)`-quasi-isometry of `L`. Then `p psi` restricted to `G` is a quasi-isometry of `G`. Let `u` be its class. By (b), applied to its composition with a coarse inverse of `u~`, it is at bounded distance from `u~`, with a bound that depends on `c`. With the claim, `d(psi(g), ug)` is bounded for `g` in `G`, so `d(psi(x), ux)` is bounded for `x` in `L`.

If `d(vx,x)` is bounded for `x` in `L`, then by the claim `v~` is at finite distance from the identity on `G`, so `v = 1`. QED

*(2.2)* For every `T` there is `r_0(T)` such that: if `u, u', y_0` in `L` and `d(uy, u'y) <= T` for all `y` with `d(y,y_0) <= r_0(T)`, then `u = u'`.

*Proof.* Put `v = y_0^(-1) u^(-1) u' y_0`. For `y = y_0 x` we have `d(uy, u'y) = d(x, vx)`. With `x = 1` we get `|v| <= T`, so there are finitely many possible `v`. For each `v != 1` among them there is `x_v` with `d(x_v, v x_v) > T`. Let `r_0(T)` be the largest `|x_v|`. QED

*(2.3)* For every `c` and `r` there is `rho_0` such that for all `rho >= rho_0`: if `psi` is a map from the ball `B_L(y_0, rho)` to `L` with `d(x,y)/c - c <= d(psi(x),psi(y)) <= c d(x,y) + c`, and every point at distance at most `rho/c - c` from `psi(y_0)` is within `c` of the image, then there is `u` in `L` with `d(psi(y), uy) <= D(c)` for all `y` in `B_L(y_0,r)`.

*Proof.* By left translations we may assume `y_0 = 1`, `psi(1) = 1`. If there is no such `rho_0`, there are counterexamples `psi_k` with `rho_k -> infinity`. Values at a given point stay in a finite ball, so a subsequence converges pointwise to a map `psi : L -> L` with the same inequalities, and every point of `L` is within `c` of the image. This is a `(c,c)`-quasi-isometry. Take `u` from (2.1). On `B(1,r)` the map `psi_k` agrees with `psi` for large `k`, a contradiction. QED

## 3. Changes of charts

Let `L` be coarsely sofic with the constants `C, Delta`. In what follows `z, z'` are vertices of a finite graph `Z`.

*(3.1)* There is `D_1`, depending only on `C` (and `L`), such that for all `s, r` the following holds for all sufficiently large `R`: if `d(z,z') <= s` and `phi, phi'` are charts at `z, z'` of radius `R` with constant `C`, then there is `u` in `L` with

`d(phi'(x), u phi(x)) <= D_1` for all `x` in `B_Z(z,r)`.

*Proof.* Let `rho = (R - s)/C - 2C`. For `y` in `L` with `d(y,phi(z)) <= rho` choose `x_y` in `B(z,R)` with `d(phi(x_y), y) <= C`. Then `d(x_y,z) <= C(rho + 2C) = R - s`, so `x_y` is in `B(z',R)`. Put `psi(y) = phi'(x_y)`. This map satisfies the inequalities of (2.3) with a constant `c` that depends only on `C`. Let us check the last condition of (2.3), with `y_0 = phi(z)`. Let `w` be at distance at most `rho/c - c` from `psi(y_0)`. The point `x_(y_0)` is within `2C^2` of `z`, so `psi(y_0)` is at bounded distance from `phi'(z')`, with a bound that depends on `C` and `s`. For large `R` there is `x'` in `B(z',R)` with `d(phi'(x'), w) <= C`. Then `d(x',z) <= C rho/c + const(C,s)`, and `d(phi(x'), y_0) <= C^2 rho/c + const(C,s) <= rho`, if `c >= 2C^2` and `R` is large. For `y = phi(x')` the points `x_y` and `x'` are within `2C^2`, so `psi(y)` is at distance at most `2C^3 + C` from `phi'(x')`. So `w` is within `c` of the image, if `c` was chosen large enough, depending on `C` only.

By (2.3), for large `R` there is `u` with `d(psi(y), uy) <= D(c)` for `y` in `B(phi(z), Cr + C)`. For `x` in `B(z,r)` take `y = phi(x)`. Since `x` and `x_y` are within `2C^2`, we get `d(phi'(x), u phi(x)) <= D(c) + 2C^3 + C =: D_1`. QED

*(3.2) Uniqueness and composition.* Let `T = 3 D_1 + 2C`. Let `r >= s` be so large that `(r - s)/C - 2C >= r_0(T)`, and `R` so large that (3.1) applies, and at least `r + s`. If `u, u'` satisfy `d(u phi(x), u' phi(x)) <= 3D_1` for all `x` in `B(z,r-s)`, then `u = u'`: every `y` with `d(y,phi(z)) <= (r-s)/C - 2C` is within `C` of some `phi(x)` with `x` in `B(z,r-s)`, so `d(uy,u'y) <= T`, and (2.2) applies.

So the element `u` of (3.1) is unique; call it `u(phi',phi)`. If `phi, phi', phi''` are charts at three vertices with pairwise distance at most `s`, then `u(phi'',phi') u(phi',phi) = u(phi'',phi)`, because on `B(z,r-s)`, which lies in `B(z',r)`, both sides, applied to `phi(x)`, are within `2D_1` and `D_1` of `phi''(x)`. In particular `u(phi,phi) = 1`.

## 4. Virtual points

Let `E` be a finite subset of `L`, closed under inverses, and let `e >= 1` be at least as large as `|h|` and `|hh'|` for all `h, h'` in `E`. Put

`q = D_1 + C`,  `s_0 = C(D_1 + 2q + C)`,  `s = 3 max(s_0, C(q + e + 2C))` (rounded up),

then `r` and `R` as in (3.2), and also `R/C - C >= q + e`. All these numbers depend on `L, C, e` only.

Call `z` *good* if it has a chart of radius `R` with constant `C`, and fix one chart `phi_z` for each good `z`. For good `z, z'` with `d(z,z') <= s` write `u_(z'z) = u(phi_z', phi_z)`.

Let `VV` be the set of all pairs `(z,l)` with `z` good, `l` in `L`, `d(phi_z(z), l) <= q`. Think of `l` as a point of the group, seen in the chart at `z`, and near `z`. Write

`(z,l) ~ (z',l')`  if  `d(z,z') <= s/3` and `l' = u_(z'z) l`.

*(4.1)* If `(z,l), (z'',l'')` are in `VV`, `d(z,z'') <= s` and `l'' = u_(z''z) l`, then `d(z,z'') <= s_0 <= s/3`, so `(z,l) ~ (z'',l'')`. *Proof:* `phi_z''(z)` is within `D_1` of `u_(z''z) phi_z(z)`, this is within `q` of `u_(z''z) l = l''`, and this is within `q` of `phi_z''(z'')`. So `d(z,z'') <= C(D_1 + 2q + C)`. QED

So `~` is an equivalence relation: transitivity follows from (3.2) and (4.1), since `2s/3 <= s`. Let `PP` be the finite set of classes. The class of `(z,l)` contains at most one pair for each `z'` with `d(z,z') <= s/3`. So it has at most `b = (Delta+1)^s` elements. Each good `z` gives the pair `(z, phi_z(z))`. So `|PP| >= (number of good vertices)/b`.

*(4.2) The action.* Let `p = [(z,l)]` be a class such that all vertices within `2s` of `z`, for all representatives, are good. Call such a class *very good*. Let `h` be in `L` with `|h| <= e`. As `d(l, lh) = |h|`, we have `d(phi_z(z), lh) <= q + e`. So there is `z*` in `B(z,R)` with `d(phi_z(z*), lh) <= C`, and `d(z,z*) <= C(q + e + 2C) <= s/3`. Put `l* = u_(z*z) l h`. Then `d(phi_z*(z*), l*) <= D_1 + C = q`, so `(z*,l*)` is in `VV`. Put `p.h = [(z*,l*)]`.

- *Well defined.* Let `(z_1,l_1) ~ (z,l)` and let `z_1*, l_1*` be chosen for it. All four vertices are within `s` of each other. By (3.2) `l_1* = u_(z_1* z_1) u_(z_1 z) l h = u_(z_1* z) l h = u_(z_1* z*) l*`. By (4.1) the two pairs are equivalent.
- *Product.* If `p` and `p.h` are very good and `|h|, |h'|, |hh'| <= e`, then `(p.h).h' = p.(hh')`: both are represented by pairs `(z', u_(z'z) l h h')` with `d(z,z') <= 2s/3`, at most `s` apart, and (4.1) applies.
- *Injective.* If `p.h = p'.h` for very good `p = [(z,l)]`, `p' = [(z',l')]`, then `d(z,z') <= s` and `u_(z'z) l h = l' h`, so `l' = u_(z'z) l`, and `p = p'` by (4.1).
- *Free.* If `p.h = p`, then `u_(z*z) l h = u_(z*z) l`, so `h = 1`.

*(4.3) Counting.* Let the share of vertices of `Z` that are not good be at most `eps`. If a class is not very good, then it has a representative `(z,l)` with a vertex within `2s` of `z` that is not good. There are at most `eps |Z| (Delta+1)^(2s)` such `z`, and for each of them at most `|B_L(q)|` elements `l`. So the share of classes in `PP` that are not very good is at most `eps (Delta+1)^(2s) |B_L(q)| b / (1 - eps)`. The numbers `s, b, q, Delta` do not depend on `eps`. So this share is as small as we like, if `eps` is small.

For `h` in `E u EE` the map `p -> p.h` is an injective map from the very good classes to `PP`. Extend it to a permutation of `PP`, and call `pi(h)` the permutation obtained in this way for `h^(-1)`. The points `p` that are not very good, or for which `p.h'^(-1)` is not very good, are a small share, the latter because `p -> p.h'^(-1)` is injective. For all other points `pi(h) pi(h') p = (p.h'^(-1)).h^(-1) = p.(hh')^(-1) = pi(hh') p` for `h, h'` in `E`, and `pi(h) p != p` for `h != 1`. As `E` was arbitrary, `L` is sofic. QED

## 5. The corollary

Let `K` be the group of Sandhu and Thom: torsion-free, hyperbolic, with a finite classifying space, not sofic (`torsion-free-nonsofic-hyperbolic-group`). Hyperbolic groups have finite asymptotic dimension (Gromov). Let `G` be the group of `finite-asdim-groups-embed-in-qi-rigid-groups` for this `K`. It contains `K`, so it is not sofic. By the theorem it is not coarsely sofic. This is the statement with `C, Delta, R, eps`.

Let `Y` be a connected graph of bounded degree, `f : Y -> G` a quasi-isometry, and suppose that `Y` with some random root is a limit of finite graphs `Z_k`, whose degrees are bounded by `Delta`. For every `R` the share of the vertices of `Z_k` whose `2R`-ball is isomorphic to the `2R`-ball of some vertex of `Y` tends to 1. By composing such an isomorphism with `f` we get, as in Section 1, charts of radius `R` with a constant that depends only on `f`. So `G` would be coarsely sofic. QED
