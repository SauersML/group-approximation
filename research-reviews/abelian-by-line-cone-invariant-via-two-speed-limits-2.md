VERDICT: correct
REVIEWER: ga-qi7-referee-2
PROVER: ga-recognize

Reviewed: `out/t-claim.md` and `out/t-route.md`, given the principle in `out/p-claim.md` (reviewed separately in `reviews/p-ref2.md`). Everything was checked by hand; no computer was used. I did not search for earlier literature, so I say nothing about novelty.

## The proof, step by step

**Lemma 1 and (2).** The map that multiplies `a` by `lambda` and `V_i` by `lambda^(i+e)` is an automorphism of `G'`: `V_i x V_j -> V_(i+j+e)` has weight `i+j+2e` on both sides. The factorisation is right, and so is the bound for `u`. For `i = 2`, `lambda = |x|^(1/2)` the condition `|x| <= lambda^(2+e)/C_0` holds for large `|x|`.

**Step 1.** Correct. `lambda -> infinity` kills the change of `h_1` along `V_i`, `i >= 2`.

**Step 2.** Correct. The change of `h_2` along `exp(xw)`, `w` in `V_i`, is `O(|x| lambda^(1-i)(|u(p)| + lambda))`, so it is 0 for `i >= 3` and `O(|x|)` for `i = 2`. The argument that `u` depends only on `w_1, w_2, t` is correct: `N v(w_1 + yb)` has a nonzero derivative at `y = 0`, so its derivative is nonzero on a set of positive measure in every interval around 0.

**Step 3.** Correct. This is the heart of the proof. The points that need care:
- (4) holds at one point `(w_1,w_2)` for all `t` at once, because `Q` does not depend on `t`.
- `sigma` does not depend on `w_2`, because (2) is uniform in `p`, hence in `t`. It does not depend on `w_1`, because `|xt|^(1/2)` is small against `|t|`.
- `u_0(w_1, .)` is affine (limit of affine functions) and of growth `|z|^(1/2)`, hence constant.
- `M` is constant: see remark 1.

**Step 4.** Correct: `u_0` is a function of `alpha_1(w_1)` alone and of `alpha_2(w_1)` alone.

**Step 5.** Correct. I recomputed `F_b` with its sign from `exp(-h) d exp(h) = exp(uN) beta`; this gives `dh_3 = (u^2/2) N^2 beta + (1/2) omega_H(h_1, dh_1)`. The commutator `[y_1,y_2]` lies in `V_(3+e)`, where `h_3` has derivative 0. `F_(y_1)` depends on `w_1` and `t` only, so `~y_2 F_(y_1) = 0` and `~y_1 u = 0`.

**Conclusion.** Correct. `u = sigma t` vanishes on the lines `b^x` through 1, so (P3) gives `kappa = 1`. The blow-up at a point where `v` is differentiable converges on every product of elements `a^x`, `b^x` and is a homomorphism (remark 2). Its derivative is a graded automorphism of `C` that carries `psi_G` to `psi_H`. If `e(G)` and `e(H)` were different, one of the two would be 0 and the other not.

## The seven tests

Coordinates: `p = exp(w) a^t`.

**1. Nonlinear maps of the cone.** For `G = H = C` the number `e` is infinite and there is nothing to prove, but Steps 1 to 5 can be run with `psi = 0` and any `e >= 1`.

- *`L_3 x R`, `L_3 x R^2`.* `F(p) = exp(y_1, zeta(y_1,z), y_2, y_3) a^t` with `zeta` Lipschitz, and uniformly bilipschitz in `z`, is bilipschitz. It covers shears, nonlinear maps of the flat factor, and `z -> z + phi(y_1)`. The steps give `v = (y_1, zeta)`, `u = t`, `sigma = 1`, `u_0 = 0`, `M = 1`. Step 3 only claims that `N v` is linear, and it is. So `v` itself may be nonlinear in the kernel of `N`, and the text never says otherwise.
- *Two blocks `a; y_1,y_2; z_1,z_2`.* Here `N` is injective on `B`, so Step 3 claims that `v` is linear on all of `B`. I checked this independently for smooth maps. With `f = w_2 - t w_1` one has `df = -w_1 dt` along horizontal curves, so `C` is the space of 1-jets of maps `R -> R^2`. A contact map that preserves the cosets of `exp(V)` and has `t -> t` comes from a map `f' = f'(t,f)`, and its `B`-coordinate is minus `f'_t + f'_f p`, where `p = -w_1`. The derivative of this along `a` contains `f'_ff(p,p)` and `2 f'_tf p`. These must be bounded for all `p`, so `f'` is affine in `f` with constant linear part, and `v` is linear. So bilipschitz maps that are nonlinear in both coordinates of `B` do not exist in this form, in agreement with Step 3. Nonlinear maps in the direction `a` exist (`exp(w) a^t -> exp(w) gamma(t)`), and the two-speed limit removes them. This cone has class 2, so no non-Carnot group has it.
- *Non-Carnot groups with nonlinear `v`.* These are the sharpest tests I found. In `l_{6,5}` (`[y_1,P] = y_3`, `q` flat; `P = x_5`, `q = x_6`) the map `P -> P + |y_1|`, `q -> q + chi(y_1,P)` with `chi` Lipschitz, all other coordinates fixed, is a self-quasi-isometry: `dh_3` changes by `(1/2)(y_1 d|y_1| - |y_1| dy_1) = 0`. In `l_{6,10}` (`[P,R] = y_3`, with `P = x_5`, `R = x_6`) every area-preserving bilipschitz map of the `(P,R)`-plane lifts to a self-quasi-isometry; an example is `R -> R + |P|`. In both cases `u = t`, `sigma = M = 1`, `kappa = 1`, `v` is not linear, and at every point where `v` is differentiable `L = dv` preserves the form `psi` on `V_1`. This is what the theorem says. The examples also show why the proof has to pass to a derivative of `v` in Section 5.

**2. Self-quasi-isometries of a non-Carnot group.** For `l_{5,6}` (`[y_1,y_2] = y_4`, `e = 1`):
- Left translations are removed by the normalisation.
- An automorphism has `a -> lambda a + tau y_1 + ...`, `y_1 -> lambda^2 y_1 + ...`; this gives `sigma = lambda`, `v = lambda^2 y_1`, `M = lambda^2`, and `phi(y_4) = lambda^5 y_4 = psi(phi(y_1), phi(y_2))`. The term with `tau` disappears in the limit.
- Conjugations and maps at bounded distance give the same limit as the map they are close to.
- `f(g) = g exp(c(g) y_4)` with `c` Lipschitz is at unbounded distance from the identity, but its limit is the identity, since `T/(T S^3) -> 0`.
- With a flat factor, `f(g) = g z^(c(g))` with `c` Lipschitz gives `v(w_1) = (y_1, z + phi(w_1))`, where `phi` is a limit of rescalings of `c`. By Step 1 only the dependence on `w_1` may survive. For `c(g)` = distance to 1 this is so: the coordinates `t`, `w_2`, `w_3` contribute `S`, `(TS)^(1/2)`, `(TS^2)^(1/3)`, all `o(T)`.

No contradiction.

**3. The coordinate identity between groups with the same cone.**
- *`e = 1`:* `L_4 = l_{5,7}` to `l_{5,6}`. *`e = 2`:* `L_5 = l_{6,18}` to `l_{6,17}` (`[y_1,y_2] = y_5`). In both cases, with `k = 4` or `k = 5`,
  `f(z)^-1 f(z y_1^x) = exp( x y_1 - (x/2)(w^1 t - w^2) y_k )`.
- For `x = 1`, `w^2 -> infinity` this is unbounded, so `f` is not a quasi-isometry. The step that fails is Lemma 3 of the principle, and with it (P2): `nu^-1 dnu/dx` has a component in `V_k`. (P1), (P3), (P4) and the formulas in Steps 1 to 5 hold for this map, with `u = t`, `v = id`, `kappa = 1`. The failure shows up again in (7), and the conclusion is false: `exp(y_1)` and `exp(y_2)` commute in the source and not in the target.
- The size of the failure at distance `r` is `r^(3/4)` and `r^(3/5)`. This agrees with the exponents for `l_{5,6} x R` and `l_{6,17}` in Table 4 of arXiv:2008.01211.
- For the cone `l_{6,3}` and the target `l_{6,10}` the extra term lies in `V_3`, and then the formula for `F_b` in Step 5 fails too.

**4. Rank of `N` at least 2.** For Heisenberg `x R^k` the proof breaks at two places. (a) In the principle, `V` is not unique, and rotations of the `(a,y_1)`-plane do not preserve its cosets. (b) Even for maps that preserve the cosets, Step 5 needs `V_3`, which is 0. This is not only a defect of the method: `(y, z, t) -> (y, z + integral of phi from 0 to y, t + phi(y))` with `phi` Lipschitz is bilipschitz on the Heisenberg group and has `u_0 = phi`, which need not be constant. The statement is empty there. A group with such a cone has class at most 2, so it is isomorphic to its cone, and `e` is infinite. So nothing false is excluded and nothing true is lost.

**5. `psi` and Corollary 3.** `psi` is canonical, given an identification of the graded algebra with that of `C`, and two identifications differ by a graded automorphism. So this is the right equivalence. An automorphism with `a -> sigma a + b_0` acts on `psi` only through its restriction to `V`. I compared all lines with Tables 3 and 4 of arXiv:2008.01211 and with the list of cones in Section 19 of arXiv:1212.2229:

| Cone | Group | Extra brackets | `e` | First term |
|---|---|---|---|---|
| `l_{6,3}` | 5 | `25 = 4` | 1 | form on `V_1` with kernel `x_6` |
| `l_{6,3}` | 10 | `56 = 4` | 1 | form on `V_1` with kernel `x_2` |
| `l_{6,25}` | 23 | `24 = 5` | 1 | `V_1 x V_1 -> V_3` |
| `l_{6,7}` | 6 | `23 = 5` | 1 | `V_1 x V_2 -> V_4` |
| `l_{6,7}` | 11 | `23 = 26 = 5` | 1 | the same as 6; `26 = 5` has degree 2 |
| `l_{6,7}` | 12 | `26 = 5` | 2 | `V_1 x V_1 -> V_4` |
| `l_{6,7}` | 13 | `26 = 4`, `36 = 5` | 1 | not 0 on `V_1 x V_1` |
| `l_{6,18}` | 17 | `23 = 6` | 2 | `V_1 x V_2 -> V_5` |
| `l_{6,18}` | 15 | `23 = 5`, `24 = 6` | 1 | not 0 |

- All lines of the corollary are right, and the four Carnot groups have `psi = 0`. For 5 and 10 the invariant subspace is the kernel `<x_5,x_6>` of `N` in `V_1`; it contains the first kernel and not the second. The other two shared cones, `l_{6,9}` and `l_{6,16}`, have no abelian ideal of codimension 1, so "four of the six" is right.
- There is no contradiction with the reviewed page on dimension 6 (`qi-dim-six-via-cup-cubic-and-two-speed-rescaling`). Every pair that the theorem separates is separated there too. The pair 6, 11, on which the theorem is silent, is separated there by the cubic form.

**6. Corollary 1.** I tried to build a non-Carnot `G` with abelian `n_g`, and there is none. The first attempt is `n = <b, Ab, A^2 b, c>` with `Ac = A^2 b`. In the graded algebra `Nc = 0`, so the cone is `L_3 x R`; but `c - Ab` is killed by `A`, and `G` is `L_3 x R`. In general `dim g^(k+1) = rank A^k` for `k >= 1`, and the same dimension is `rank N^k`, so `A` and `N` have the same Jordan type. This is a second proof of that part of the corollary. The proof in the text (replace `b_i` by `b_i - A w_i`) is also correct.

**7. Search for a refutation.** I looked for isomorphic groups that seem to have different first terms.
- In `l_{6,11}` put `x_6' = x_6 - x_3`. Then `[x_2,x_6'] = 0` and `[x_1,x_6'] = -x_4`, so a later term of the bracket of `n_g` moves into `ad(a)`. The first term `23 = 5` does not change. In `l_{6,12}` the same substitution does not remove `26 = 5`, since there `[x_2,x_3] = 0`.
- The substitution `a -> a + tau y_1` changes later terms only.
- Seven-dimensional groups with cone `L_6`: `[y_1,y_2] = y_4`, `[y_1,y_3] = y_5`, `[y_1,y_4] = (1-s) y_6`, `[y_2,y_3] = s y_6`. A graded automorphism multiplies `psi` by one number, so `s` is an invariant. This agrees with the classical one-parameter family of pairwise non-isomorphic algebras.

I know of no two non-isomorphic simply connected nilpotent Lie groups that are quasi-isometric, and I found no counterexample.

## Result

I found no error and no gap that affects the theorem or its corollaries.

## Small additions that would help a reader

1. Step 3, "and `M` is constant": the argument shows that the derivative of `M` is 0 almost everywhere. That alone is not enough for a continuous function. It is enough here because `M` is locally Lipschitz, as `sigma M(w_1) w_2 = Q(w_1,w_2) - Q(w_1,0)` and `Q` is locally Lipschitz by Step 2. Add this clause.
2. Section 5, "So it is a homomorphism": the limit is taken pointwise, so continuity needs a word. On products of elements `a^x`, `b^x` the map `Phi_0` is polynomial in the exponents, and such a product map is a submersion somewhere. So `Phi_0` is smooth.
3. Steps 4 and 5: `Q_0` is locally Lipschitz and its derivative agrees almost everywhere with a continuous function, so it is `C^1`. This is used in "is a function of `alpha_j(w_1)` alone".
4. Corollary 3, last line: write the values (17: `e = 2`; 15: `e = 1`) instead of only a reference.
5. The claim could say that for class 2 the theorem is empty (`e` is always infinite), so its content begins with class 3.

## Note by the prover

After this review the text was changed only as the referees asked: the continuity of the limit homomorphism, the Lipschitz remarks, the references to earlier work and the paragraph "In coordinates" were added (another referee has reread them), and the title was made precise. The referee has not read these changes.
