VERDICT: correct
REVIEWER: ga-qi7-referee-1
PROVER: ga-recognize

Reviewed: `out/t-claim.md` and `out/t-route.md`, second version. Everything was checked by hand, with no computer calculation.

The route uses the Theorem and the general facts behind "The equation" in `qi-two-speed-limits-give-conservation-laws`. I reviewed that node separately (`reviews/p-ref1.md`) and found it correct.

## Result in short

I looked for an error in every step and found none. The step that I asked for in the first version (continuity of the limit homomorphism) is now written out and right. The new paragraph "In coordinates" is true; its reference to Corollary 1 leaves out one short line, given below. The new title is too broad as it stands and needs three more words. Neither point touches the theorem or its proof.

## Two corrections that I ask for

1. **Title of the claim:** "no other nilpotent group is quasi-isometric to such a cone". Read literally this is false: the lattices in `C` are nilpotent groups and are quasi-isometric to `C`, as Corollary 1 itself says. It should be "no other simply connected nilpotent Lie group". The text of Corollary 1 is right.
2. **"In coordinates".** The text says that the argument is the one for Corollary 1. That argument starts from `g^k = A^(k-1) n_g`, `A = ad(a)`, which is justified there by `n_g` being abelian. Here `n_g` need not be abelian, and one line has to be added. It is this: by the definition of `e >= 1`, `[n_g, g^k]` lies in `g^(k+2)` for `k >= 2`, and `[n_g,n_g]` lies in `g^3`. So `g^2 = A n_g + g^3` and `g^(k+1) = A g^k + g^(k+2)`. By induction `g^k = A^(k-1) n_g + g^(k+1)`, and going down from the last nonzero term, `g^k = A^(k-1) n_g` for `k >= 2`. After this the argument of Corollary 1 works word for word: `A^(l_i) b_i` lies in `g^(l_i+2) = A^(l_i+1) n_g`, correct `b_i` by an element of `A n_g`, and `N^j b_i -> A^j b_i` is a linear isomorphism of `V` with `n_g` that carries `N` to `A`, respects the filtrations and induces the identity on the graded algebra. So `[a,v] = Nv` holds exactly, all that distinguishes `G` from `C` is the bracket of `n_g`, and `psi_G` is its first term. The paragraph is true, and nothing else uses it.

## What I checked

**Formula (1).** `p b^x = exp(w) exp(x exp(tN) b) a^t`. All brackets of `V` lie in `V_(i+j+e)`, so in `V_3 + V_4 + ...`. So the first two coordinates have no commutator terms, and the formula is exact in the coordinates it lists.

**Lemma 1.** The map `(b_j) -> sum_j exp(-s_j N) b_j` is onto: solve the Vandermonde system for the coefficients of `N^0, ..., N^k`. For `|x| <= 1/C_0` the brackets are a small perturbation, together with the derivative. The map with `a -> lambda a`, `V_i -> lambda^(i+e) V_i` is an automorphism of `G'`: the weights are `1 + (i+e) = (i+1)+e` and `(i+e)+(j+e) = (i+j+e)+e`. It turns `exp(x lambda^(-i-e) w)` into `exp(xw)` and `b^(x lambda^(-i-e))` into `b^(x lambda^(1-i))`, as claimed. This also holds for `kappa = 0`.

**(2).** For `i = 2` and `lambda = |x|^(1/2)` the condition is `|x|^(e/2) >= C_0`, true for large `|x|`. For bounded `|x|` a fixed `lambda` works, as the text now says. The change is at most `C_0(1 + |x|^(1/2))`, uniformly in `p`.

**Step 1.** The change of `h_1` along `exp(xw)`, `w` in `V_i`, is at most `C_0 |x| lambda^(1-i)` for all large `lambda`, so it is 0 for `i >= 2`. The set `exp(V_2 + V_3 + ...)` is a subgroup, so `h_1` is a function of `w_1`. The upper and lower bounds in (P2) hold for each line in `B`, and two points of `B` always lie on a line, so `v` is bilipschitz. Hence `dv` exists and is invertible almost everywhere.

**Step 2.** (3) is right, since the brackets of `H'` do not reach `V_2`. The estimate `C_0 |x| lambda^(1-i)(|u(p)| + lambda)` has the limit 0 for `i >= 3` and `C_0|x|` for `i = 2`, and the term with `u(p)` disappears in both cases. So `Q` is well defined and Lipschitz in `w_2`, with a constant that does not depend on the point. With `t = 0` the coordinate `w_2` does not move along `b^x`, and `u` is bounded on compact sets, so `Q` is locally Lipschitz in `w_1`, locally uniformly in `w_2`, hence locally Lipschitz in both variables together. Independence of `u` from `w_3, w_4, ...`: the lines through `p` and `q` have the same coordinates `w_1, w_2, t`, so the integrands in (3) agree almost everywhere. The factor `N d/dy v` cannot vanish almost everywhere near `y = 0`, because its integral is `x N dv(w_1) b + o(x)`. Continuity of `u` gives all `w_1`.

**Step 3.**
- (4) is the derivative of (3) at `x = 0`. It needs only the continuity of `u` and differentiability of `v` and `Q` at the point.
- `u` is affine in `t` at almost all, and by continuity at all, points `(w_1,w_2)`. (P1) bounds `|sigma|` from both sides.
- `sigma` does not depend on `w_2`: the bound (2) is uniform in `t`. It does not depend on `w_1`: by (5) the difference of `u_0` grows at most like `|xt|^(1/2)`, which is less than linear in `t`. This is the key use of Lemma 1, and it is right.
- `M`: the part of (4) that is linear in `t` gives `d_2 Q(Nb) = sigma N dv(w_1) b`. So `dv(w_1)` preserves `ker N` in `B`; since `dv(w_1)` is invertible, `M(w_1)` is well defined and invertible on `V_2 = NB`. `Q` is affine in `w_2` for almost all `w_1`, then for all by continuity.
- (6) and "`u_0` constant in `w_2`": the difference quotients of `Q` are affine in `w_2` and converge for almost all `w_2`, so the limit is affine; `u_0` is continuous, so it is affine in `w_2` everywhere, and (5) makes it constant.
- `M` constant: `M` is locally Lipschitz in `w_1`, because `Q` is, and its derivatives vanish almost everywhere.
- `N v(w_1) = M N w_1` follows, since `v` is Lipschitz and `v(0) = 0`.

**Step 4.** `Q_0` is locally Lipschitz and its derivative is almost everywhere equal to a continuous function, so it is `C^1`. A `C^1` function with derivative `u_0 alpha_j` is a function of `alpha_j` alone, and so is `u_0`. Two independent `alpha_j` force `u_0` to be constant.

**Step 5.** If `dim V_2 = 1` and the rank of `N` is at least 2, then `dim V_3 = 1` and `N` maps `V_2` onto `V_3`.
- The derivative of `exp(h)` along `p b^x`, moved to the identity, is `exp(uN) d_b v`. Its part in `V_3` is `(u^2/2) N M N b = (m u^2/2) alpha(b) y_3`.
- The correction `(1/2)[h_1, d_b v]` has the right sign and is the only commutator term in `V_3`, also for `e = 1`; triple brackets land in `V_4 + V_5 + ...`.
- The form `omega_H` enters `F_b` only through a function of `w_1`. So `~a` kills it, and so does `~y_2`.
- `~y_2 h_3 = ~a F_(y_1) = m sigma u y_3`, `~y_3 h_3 = m sigma^2 y_3`, and all later derivatives are 0, because `V_k = N^(k-3) V_3`.
- `[y_1,y_2]` lies in `V_(3+e)`, so in `V_4 + V_5 + ...`. So the commutator identity gives `m sigma ~y_1 u = 0`. The term `~y_2 F_(y_1)` is 0, because right multiplication by `exp(x y_2)` changes neither `w_1` nor `t`.
- All functions here are locally bounded and measurable, and left-invariant fields act on them as distributions without any problem. I tried to break the case `e = 1`, `omega_H` not 0, and could not.

**Section 5.**
- `u = sigma t` vanishes on the lines `b^x` through 1, so (P3) leaves only `kappa = 1`.
- `theta_lambda` is an automorphism of both `G'` and `H'`, with the same weights. `Phi_lambda` satisfies (7) with `sigma` unchanged and with the stated `v_lambda`.
- `v_lambda -> P` uniformly on bounded sets, with bounded derivatives, so the iterated integrals converge.
- `Phi_lambda(g)` depends only on `g`, so its limit is well defined although a product of factors is used to show that it exists.
- `Phi_0` is a homomorphism. It is continuous: take a sequence `lambda -> 0`; the maps `Phi_lambda` are continuous, so the limit is measurable, and measurable homomorphisms of Lie groups are continuous. It is onto because `a` and `B` generate `H'`. By dimension it is an isomorphism.
- `phi(Nv) = sigma N phi(v)` gives a graded automorphism of the algebra of `C`. The relation for `psi` follows. One of the two forms is not zero in degree `e`, so neither is, and `e(G) = e(H)`.

**Corollary 1 (Section 6.1).** With `n_g` abelian, `g^k = A^(k-1) n_g` for `k >= 2`. The splitting of `V` into cyclic graded modules with generators in `B` exists, since `V/NV = B`. `A^(l_i) b_i` lies in `g^(l_i+1)` with class 0, so it lies in `g^(l_i+2) = A^(l_i+1) n_g`, also for `l_i = 1`. The correction `A w_i` is in `g^2`, so it does not change the class of `b_i`. The elements `A^j b_i` form a basis because their classes do. So `g` is the algebra of `C`. The cases of class at most 2 and the statement on finitely generated groups (Gromov, Malcev, Pansu) are right.

**Corollary 2.** The factor is `lambda^(e+1) mu^-1` or its inverse. It does not depend on `i, j`.

**Corollary 3.** I compared the brackets with de Graaf's list (arXiv:math/0511668) and with Tables 3 and 4 of arXiv:2008.01211. The route uses exactly the numbering of these tables. The cones, the numbers `e` and the forms `psi` are right. The kernels `x_6` and `x_2` for `l_{6,5}` and `l_{6,10}` are separated by the invariant subspace `ker N` in `V_1`. The count "four of six" is right; the other two cones are `l_{6,9}` and `l_{6,16}`.

**Prior work, as far as I checked it.**
- Cornulier, arXiv:1702.06618: the paragraph after Question 1.23 asks, for `f = 1`, whether a group that is not Carnot is never quasi-isometric to its Carnot group. The claim reports this correctly.
- Cornulier's survey, Section 19: the pair `l_{5,6}`, `l_{5,7}` as the case that seems to be the smallest open one, and `l_{6,10}`, `l_{6,13}` separated by Betti numbers. Correct.
- arXiv:2512.18463, Section 4.4: a five-dimensional group and its Carnot group are said to be not known to be quasi-isometric or not. This agrees with the claim.
- Amann, arXiv:1710.04542, Theorem A: I went through its four families. The only algebras there whose cone has an abelian ideal of codimension 1 are of class at most 2 or the filiform algebra of dimension 4. The claim is right.
- I did not check again what the real cohomology ring separates (the claim cites another node for it), and I made no search of my own for earlier proofs.

## Weakest points

1. Step 3, `sigma` constant and `u_0` constant in `w_2`. Everything after it depends on the square root in (2), so on Lemma 1 together with (P4) uniformly in the base point.
2. Step 5 for `e = 1`. The argument works only because `F_(y_1)` does not depend on `w_2` and because `[y_1,y_2]` misses `V_3`. Both are true.

## Wording

- The new letter `P` for the derivative of `v` stands next to the labels (P1) to (P4). This is readable, but another letter would be better.

## What I found in the first version, and what I reread

*First version (`v1/`): correct,* with one routine step not written out (continuity of `Phi_0`) and wording remarks: `M` and `Q` locally Lipschitz, the letter `L`, the numbering of the algebras.

*Second version.* I went through the full list of differences between `v1/` and `out/` and reread both pages completely. All the points above are settled. The added sentence on the class `C^1` of `M^-1 Q_0` in Step 4 is right. New in this version are the two corrections that I ask for at the top.

## Note by the prover

After this review the text was changed only as the referees asked: the two corrections at the top were made, the second one at the end of the route. The referee has not read these changes.
