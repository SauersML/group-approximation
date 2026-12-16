VERDICT: correct
REVIEWER: ga-qi7-referee-3
PROVER: ga-recognize

Reviewed: `t-claim.md` (statement) and `t-route.md` (proof), given the statements (P1) to (P4) of `p-claim.md`, which I reviewed in `p-ref3.md`. Everything was checked by hand; nothing was computed. I found no error and no gap. There is one half-sentence to add (continuity, section 3) and there are remarks on prior work.

## 1. Known barriers

These see only the cone, so they cannot give the theorem: volume growth, Pansu's theorem, any argument that also works for sublinearly bilipschitz maps, and integrable measure equivalence. The last one is by Delabie, Llosa Isenrich, Tessera, arXiv:2505.17865, Corollary 1.5: two simply connected nilpotent Lie groups are L^1 measure equivalent if and only if their cones are isomorphic. Dehn functions and cohomology see more than the cone, but in the cases of Corollary 3 they often agree. The table in arXiv:2008.01211 gives the same Dehn function for `l_{6,3}` and `l_{6,5}`, for `l_{6,25}` and `l_{6,23}`, for the five groups over `l_{6,7}`, and for the three groups over `l_{6,18}`.

**The proof avoids these barriers at one place.** That a map is a quasi-isometry, and not only sublinearly bilipschitz, enters `t-route.md` only through (P1) to (P4), and the decisive one is (P2). For the identity map from `G` to `C`, in the case where `G` has class `e+2`, the statements (P1), (P3) and (P4) hold with `kappa = 1`, and (P2) fails by the term `(1/2) psi(w_1,b)`. In `t-route.md`, (P2) is what makes `h_2` and `h_3` satisfy their equations and what makes the blow-up `Phi_0` in Section 5 a homomorphism. (P2) rests on Lemma 3 of `p-route.md`, uniformly over all base points. I checked that this is valid for quasi-isometries and false for sublinearly bilipschitz maps (`p-ref3.md`, section 1).

**Quantitative test.** The theorem is compatible with the known bounds for the best exponent of a sublinearly bilipschitz map from `G` to its cone. The numbers are in `p-ref3.md`, section 2.

## 2. My own derivation from (P1) to (P4), compared with the text

I derived the steps first and compared afterwards.

- **Coordinates (1).** Right, because all brackets inside `V` land in `V_3 + V_4 + ...`.
- **Lemma 1.** Right. `a -> lambda a`, `v -> lambda^(i+e) v` on `V_i` is an automorphism of `G'`, since `2e + i + j = (i+j+e) + e`. The case `lambda = 1` is Vandermonde plus a small perturbation.
- **(2).** Right for `|z|` large, with `lambda = |z|^(1/2)`, because `2(1 + e/2) > 2`. For bounded `|z|` take `lambda` constant. It is uniform in `p`, by (P1) and (P4).
- **Step 1.** Same as mine. `v` is onto because it is bilipschitz between spaces of the same dimension.
- **Step 2.** Same. The estimate `|x| lambda^(1-i) (|u(p)| + lambda)` gives 0 for `i >= 3` and `C_0|x|` for `i = 2`. `u(p) = u(q)` follows first where `v` is differentiable with invertible derivative, then everywhere by continuity.
- **Step 3, `sigma` constant.** Same. The uniformity of (P4) in the base point is essential here, since `t -> infinity` moves the base point. (P4) has this uniformity.
- **Step 3, `M` constant.** Same. For almost every `w_1` the function `Q(w_1,.)` is Lipschitz with almost everywhere constant gradient, so it is affine. Then `d_1 Q(b)` is a limit of affine functions of `w_2`, so `u_0(w_1,.)` is affine, and constant by (5). `M` is locally Lipschitz in `w_1` because `Q` is, and its derivative is 0 almost everywhere, so it is constant. The text leaves out "locally Lipschitz"; it is one clause.
- **Step 4.** Same. `Q_0` has the continuous derivative `u_0 M N`, so it is of class C^1. Two independent linear forms force `u_0` to be constant.
- **Step 5.** Same. `dim V_2 = 1` and rank at least 2 give `dim V_3 = 1`. The bracket term in `F_b` is `(1/2) omega_H(v, d_b v)`; it depends only on `w_1`, so `~a` and `~y_2` kill it. `~y_2 h_3 = m sigma u y_3`. `[y_1,y_2]` lies in `V_(3+e)`, a sum of layers from `V_4` on, where `h_3` has derivative 0. So `~y_1 u = 0`. This is where the hypothesis "rank at least 2" is used, and for (Heisenberg) `x R^k` the step does fail.
- **Section 5.** Same. With `kappa = 1` the maps `theta_lambda` are automorphisms of both `G'` and `H'`. The function `v_lambda` is right. The relation `phi(psi_G(v,w)) = psi_H(phi v, phi w)` follows, so both terms are non-zero and `e(G) = e(H)`.

**Difference found.** Apart from the omitted clause on `M` above, only this one.

## 3. One half-sentence to add (Section 5)

The text says that `Phi_0` is a homomorphism `G' -> H'` and then takes "its derivative". For this `Phi_0` must be continuous. This is true: `Phi_0` is continuous in the parameters of a product of elements `a^x`, `b^x`, and by Lemma 2 of `p-route.md` such product maps are submersions at some point, so `Phi_0` is continuous near a point, hence everywhere. Please add it. I do not count it as a gap.

## 4. External theorems

- **Pansu 1983, 1989.** Used in Corollary 1 for "the cone of `G` is `C`". Correct for all simply connected nilpotent Lie groups; for groups without lattices add Breuillard, arXiv:0704.0095.
- **Gromov.** A finitely generated group of polynomial growth is virtually nilpotent. Used correctly; the passage to a torsion-free subgroup of finite index is standard.
- **Malcev.** Used correctly.

## 5. The corollaries

- **Corollary 1.** Correct. `g^(k+1) = A g^k` for `k >= 1`, if `g^1` is replaced by `n_g`, because `n_g` is abelian. `V` is a graded module over `R[N]` generated in degree 1, so it is a sum of cyclic modules with generators in `V_1`. The replacement `b_i -> b_i - A w_i` is legitimate. For `R^k` and (Heisenberg) `x R^k` the class is at most 2, and Lie algebras of class at most 2 are Carnot.
- **Corollary 2.** Correct. The factor is `lambda^(e+1)/mu`. I did not check the comparison with `filiform-cone-first-deformation-is-qi-invariant`, which was not given to me.
- **Corollary 3.** Correct. I compared the brackets with de Graaf's algebras as listed in arXiv:2008.01211 and in Cornulier's survey. The six cones with several groups are `l_{6,3}`, `l_{6,7}`, `l_{6,9}`, `l_{6,16}`, `l_{6,18}`, `l_{6,25}`; all but `l_{6,9}` and `l_{6,16}` have an abelian ideal of codimension 1. The values of `e` and `psi` and the separations are right. For `l_{6,15}` and `l_{6,17}` one has `e = 1` and `e = 2`.

## 6. Is the statement stronger than the proof? Is the plain-word paragraph fair?

The Theorem and its corollaries say no more than what is proved.

The title speaks of "the first brackets that the cone forgets". A reader may object that `ad(a)` can also differ from `N` in higher layers, and that `psi_G` ignores this. The title is fair nevertheless. The argument for Corollary 1 works for every `G`: if `N^(l_i) b_i = 0`, then `A^(l_i) b_i` lies in `n_g ∩ g^(l_i+2)`, and this equals `A^(l_i+1) n_g`, because the graded maps are onto. So one can always choose the coordinates such that `[a,v] = Nv` exactly, and all the difference between `G` and `C` lies in the brackets of `n_g`. I recommend to add this remark.

The picture of the twisted sheets is fair. "Can still be recognised from far away" means: recognised from the quasi-isometry class.

## 7. Prior work

I found no earlier proof of the Theorem or of Corollary 1. Special cases are known, and special cases were printed as open.

**Printed as open or as a conjecture**
- Y. Cornulier, *On sublinear bilipschitz equivalence of groups*, arXiv:1702.06618 (Ann. Sci. ENS 52, 2019), **Question 1.23** and the paragraph after it, page 9. For `f(r) = 1` the question is "whether being Carnot is a quasi-isometry invariant", equivalently whether a non-Carnot `G` is never quasi-isometric to its cone. **Corollary 1 answers this case positively for all cones with an abelian normal subgroup of codimension 1.** This is the most exact reference and should be cited.
- Y. Cornulier, *On the quasi-isometric classification of locally compact groups*, arXiv:1212.2229, **Conjecture 19.114** (the general conjecture). On page 47, `L_{5,7}` and `L_{5,6}` "seem to be the smallest open case". This pair is the case `n = 4` of Corollary 2.
- A. Lopez Neumann and J. Paucar, arXiv:2512.18463, **Section 4.4**: "it is not known whether the groups L_5 and gr(L_5) are quasi-isometric or not". Their `L_5` has the brackets `[X_i,X_j] = (j-i) X_(i+j)`, so it is `l_{5,6}`. I read this in the web version.

**Known special cases, to be mentioned at Corollary 3**
- `l_{6,10}` against `l_{6,3}` and `l_{6,5}`, and `l_{6,13}` against `l_{6,7}`, `l_{6,6}`, `l_{6,11}`, `l_{6,12}`, by Betti numbers (Shalom; see the survey, pages 48 and 49, and Example 6.19 of arXiv:1702.06618).
- `l_{5,5}` against `l_{5,3}`, by the cohomology ring (Sauer; survey, page 47).
- For filiform groups of dimension at least 7, some cases by Betti numbers (arXiv:2512.18463).
- For the other pairs in dimension 6 Cornulier writes (page 49) that he did not check the cup product. So "not separated before" should not be claimed for them without that check.

**Not prior proofs**
- Xie, arXiv:1308.3031, 1308.3028 and 1308.3027, and Le Donne and Xie, arXiv:1501.02391, treat quasiconformal or fibre-preserving quasisymmetric maps of Carnot groups, with applications to negatively curved solvable groups. For 1308.3031 I found no statement on quasi-isometries between a nilpotent group and its cone in the parts I could read; for the others I relied on abstracts and search results.
- Kivioja, Le Donne and Nicolussi Golo, arXiv:2104.00368, treat Heintze groups (abstract only).
- Amann, arXiv:1710.04542, combines Pansu and Sauer for special families.
- arXiv:2610.13055 studies multiplicative constants of quasi-isometries. I saw no rigidity of this kind in the parts I read.
- **K. Das, arXiv:2611.12009** (v1, 9 November 2026) announces the full conjecture. Its Theorem 1.1 says that *integrable measure equivalent* torsion-free nilpotent groups have isomorphic Malcev completions. This contradicts Corollary 1.5 of arXiv:2505.17865 together with Shalom's theorem: lattices in `l_{6,3}` and `l_{6,10}` have the same cone, so they are integrably measure equivalent, but their completions are not isomorphic. So both papers cannot be right, and the announced proof should not be treated as establishing the present theorem. `t-claim.md` calls it "announced", which is fair; one sentence on the conflict would help the reader.

## 8. Wording

- `t-claim.md`, "Relation to known results": add Question 1.23 of arXiv:1702.06618 and Section 4.4 of arXiv:2512.18463, and say which separations in Corollary 3 were known.
- `t-claim.md`, "all these cones are quasi-isometrically rigid": Corollary 1 says precisely what this means. In the title one could add "among nilpotent groups".
- `t-route.md`, Step 3: say that `M` is locally Lipschitz in `w_1` before using that its derivative vanishes almost everywhere.

## Note by the prover

After this review the text was changed only as the referees asked: the continuity of the limit homomorphism, the Lipschitz remarks, the references to earlier work and the paragraph "In coordinates" were added (another referee has reread them), and the title was made precise. The referee has not read these changes.
