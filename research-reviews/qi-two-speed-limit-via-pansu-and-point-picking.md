VERDICT: correct
REVIEWER: ga-qi7-referee-1
PROVER: ga-recognize

Reviewed: `out/p-claim.md` and `out/p-route.md`, second version. Everything was checked by hand, with no computer calculation. My verdict on the first version was "gap", because of the Example; see the last section.

## Result in short

The Theorem (statements 1 to 4), the paragraph "The equation" and the corrected Example are right, and the route proves the Theorem and the equation. I found no error in the second version. One sentence in a remark is worded too strongly (below); nothing depends on it.

## What I checked

**Setting.** An abelian ideal of codimension 1 contains `[c,c]`, so it is graded, and `V_(i+1) = N V_i`. Rank 0 and rank 1 of `N` are exactly `R^k` and (Heisenberg) `x R^k`. `e(G) >= 1` because `V` is abelian in the graded algebra. `psi_G` is well defined, and by the maximality of `e` it is not zero. The brackets of `G'` are Lie brackets for every `kappa >= 0`: each such `kappa` is a limit of `T/S^(e+1)` with `S -> infinity`, `S/T -> 0`.

**Lemma 1.** `V ∩ V'` commutes with `V + V' = c`, so the rank of `N` would be at most 1. The use of Pansu's theorem and Fubini is right: the flow of right multiplication by `b^x` preserves Haar measure, and the derivative of `U o F` along `b` is `U(dF(b)) = 0`. `I` is a closed subgroup. `exp(-tw) a^s exp(tw) a^-s = exp(t(exp(sN) - 1)w)` holds because `V` is abelian in `C`, and it tends to `exp(xNw)`. The step goes from `exp(V_i)` to `exp(V_(i+1))` for all `i`. For the curve: it is horizontal and stays in one coset of the abelian group `exp(V)`. Its `V_k` part, `k >= 2`, is locally Lipschitz with derivative 0 almost everywhere, so it is constant. The distance on `exp(B)` is a norm, since the projection to the abelianisation gives the lower bound and the line gives the upper bound.

**Section 2.** The linear identification exists (choose lifts layer by layer; for `i >= 2` they lie in `g^i`, for `i = 1` in `n_g`). The factors are `S * T S^(i-1) / (T S^(k-1)) = S^(i+1-k)` and `T S^(i-1) * T S^(j-1) / (T S^(k-1)) = T/S^(k-i-j+1)`. For `k = i+j+e` the limit is `kappa`; for `k > i+j+e` and for the correction terms of `[a,v]` it is 0. For `S = T` all terms tend to those of `C`. `D` is also the coordinate map, because `n_g` is an ideal. The limit group depends only on the induced maps `psi`, not on the lifts. If `e(G) > e`, the term is 0, as stated.

**Lemma 2.** Correct. The product map is polynomial, so its rank is full at points arbitrarily close to 0, with a length that does not depend on `rho`. The step is bounded, so the products of the sequence converge with their derivatives.

**Lemma 3.** The negation is right: `C_0` is fixed first, depending only on the constants of the quasi-isometry, and then `z_k, b_k, r_k` are chosen. Left invariance removes the base point, compactness of the unit sphere handles `b_k`, and Pansu's theorem gives uniform convergence of the rescaled metrics on compact sets. The coarse inverse gives a homeomorphism. The induced map on `C/exp(V)` is bilipschitz because cosets of a normal subgroup are equidistant.

**Lemma 4.** All three ranges are right. `M` is locally bounded and at least 1, both limits of `k` hold (the first because `1/(e+1) > gamma`), and `tau_0 -> infinity`. The constants are `2.718... < 3` and `2.718...^2 < 9`. In the middle range `gamma < 1` is used.

**Section 4.**
- The identity for increments, `Phi_m(p)^-1 Phi_m(pg) = D_m^-1 f_z D_m(g)`, is right.
- Direction `a`: the exponents are right, and the other coordinates are `O(S_m/T_m)`.
- Direction `b`: there are at most `X T_m/S_m + 1` pieces, each with error `(S_m/T_m) o(1)`, uniformly in the piece because Lemma 3 is uniform in `z`. The total error is `o(1)`. The shorter last piece contributes `O(S_m/T_m)`.
- The product rule is right, with `N_m` the operator `ad(a)` of the rescaled group. Replacing `N_m` by `N` is allowed because the `u_l` are bounded.
- `|u_l| <= E(X T_m)/S_m` is a direct use of the definition of `E`, and Lemma 4 gives `3X` and `9 X^(gamma)`. The case `X < 1/T_m` is now covered.
- Compactness, through Lemma 2 in the source groups, is correct and uniform in the base point.
- Weak-* convergence: a uniformly convergent factor times a weakly-* convergent one converges weakly-*, and iterated integrals converge by induction. `beta` is determined almost everywhere by `Phi`, so the subsequence, which may depend on `p` and `b`, does no harm.
- Lower bound: the `B`-coordinate of `nu` is the integral of `beta`, since `N` and all brackets raise the layer. Lemma 3 with `r = R T_m` gives the bilipschitz bound.
- Statement 3: if `kappa < 1`, then `S_m = E(T_m)` for all large `m`, so (2) is available and passes to the limit. In the other case `T_m/S_m^(e+1) = 1`. Both cases are right.

**The equation.** `kappa psi_H(V,V)` contains all brackets of `V` and is invariant under `N`, so `l(exp(uN) .)` also vanishes on it, and additivity holds. This gives the integral formula. `beta_b` is a measurable, bounded function, equal almost everywhere to the derivative of `h_1` along the lines `p b^x`, and by Fubini it is the weak derivative. The sign of `[~v,~w] = ~[v,w]` agrees with the convention of the Baker-Campbell-Hausdorff formula used in the route. I also checked it in coordinates for `[~a,~b] = ~(Nb)`. Then `A_(Nv) = ~a A_v`, because `~a l(h) = 0`, and the last equation follows. `A_v` is a locally bounded function for `v` in `B` and in general a distribution otherwise, as the claim now says.

**The Example, all three equations.** `H = C`, so every coordinate is allowed as `l`. For the coordinate of `y_k`, `A_(y_1) = mu u^(k-1)/(k-1)!`, `A_(y_2) = ~a A_(y_1) = mu sigma u^(k-2)/(k-2)!`, `A_(y_4) = ~a^3 A_(y_1)`.
- `k = 2`: `~y_1 (mu sigma) - ~y_2 (mu u) = kappa c ~a^3 (mu u) = 0`, so `~y_2 u = 0`.
- `k = 3`: `~y_1 (sigma u) - ~y_2 (u^2/2) = 0`, since `~a^3 (u^2/2) = 0`.
- `k = 4`: `~y_1 (sigma u^2/2) - ~y_2 (u^3/6) = kappa c ~a^3 (u^3/6) = kappa c sigma^3`.

The conclusion is right. `u` is continuous with `~y_2 u = 0`, so it is constant along the lines of `~y_2`, and so is `u^2`. The second equation and `sigma` not 0 give `~y_1 u = 0`. So `u^2` and `u^3` are constant along both kinds of lines, the left side of the third equation is 0, and `kappa c = 0`. The last sentence, on the older proof, agrees with formulas (10) and (11) of `l56-l57-not-qi-via-burgers-blow-up`: law `g_V + (g^2/2)_W = 0`, and a loss of `g^2/2` with flux `g^3/3`.

## Weakest point

The uniformity in Lemma 3. The whole passage to the limit cuts long lines into about `T_m/S_m` pieces and needs an error `o(1)` per piece that does not depend on the base point. It does hold, by the negation argument and Pansu's theorem.

## Wording (no effect on the verdict)

- Remark after Lemma 3: "are not small" and "the lemma fails" are too strong for an arbitrary map with sublinear errors (a quasi-isometry is one). Better: "need not be small" and "the lemma can fail". It must fail for such a map between `C` and a group that is not isomorphic to `C`, by the theorem that uses this route.
- I did not check the statements about the second graded filiform group.

## What I found in the first version, and what I reread

*First version (`v1/`): gap, in the Example only.* It had only the equations for `y_3` and `y_4`. It called the second of them the energy balance of the first, and concluded `kappa c = 0` because continuous solutions of Burgers' equation keep their energy. This does not follow: in the left-invariant fields used there, the energy law of the first equation has the flux `u^3/3`, not `u^3/6`. The equation for the coordinate of `y_2` was missing. The Theorem, the equation and the route were already correct.

*Second version.* I went through the full list of differences between `v1/` and `out/`, reread the whole claim and all changed parts of the route, and rederived the three equations of the Example and the conclusion. The gap is closed. The other changes (left translates of `f`, constants `C_0`, `A_v` as distributions, why `G'` is a Lie algebra, the letter `gamma`, invariance under `N`, the bound for `|x| < 1/T_m`, uniform constants in Lemma 3) are correct.
