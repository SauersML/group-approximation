VERDICT: correct
REVIEWER: ref-drift
PROVER: ga-recognize

Note by the author, added at landing. This report was written about the first version. After it all changes W1 to W8 were made, in these words or nearly so. Both strengthenings were taken over: S1 replaces the first part 3 (potential `-x log Q`), and S2 is now part 1. S1 and S2 were found by the reviewer; the author of the route checked them by hand. Nobody else has read the new version. File names such as `out/...`, `src/...` and `ref/...` are those of a private work folder.

Scope: `out/drift-claim.md` and `out/drift-route.md`, all steps, by hand; the three questions against `src/1308.3034.txt`; a web search for an earlier answer. Part 1 of `rigid-cone-nilpotent-groups-qi-iff-isomorphic` was taken as given. The reviewer is an AI.

All four parts of the theorem are correct. One sentence of the route is false as written (W3; one-line repair, the conclusion stands). The title and the plain words claim more than part 4 proves (W1). Two credits are missing (W5, W6). Two strengthenings are offered (S1, S2); S1 changes what part 3 should say.

# 1. What I checked, step by step

**(0) and conventions.** `d(z,w) = |z^-1 w|`, left invariant. (0) is the ball-box estimate. Fine.

**Part 1.**
- `F(w)^-1 F(z) = w^-1 exp(cv) z`, and `Ad(w^-1)(cv) = cv - c[w_1,v] = cv + c[v,w_1]`. Right, class 2 is used here.
- `c = log((2+|z|)/(2+|w|)) <= log(1 + D/(2+|w|))`, so `c <= log(1+D)` and `c|w| <= D|w|/(2+|w|) <= D`. Right.
- `| |hk| - |k| | <= |h|`, then (0). `log(1+D) <= C(1 + D^(1/2))`, so the estimate of the theorem follows, and it gives a quasi-isometric embedding.
- Onto: `z^-1 exp(s a v) z = exp(s a v + s a [v,z_1])`, of size `O(a + (a|z|)^(1/2)) = o(|z|)` uniformly in `s`. So the homotopy is proper on `[0,1] x N`. Right.
- Fibres: `F(zn)_1 = z_1 + a(zn)v`, and `|zn| -> infinity`. A set within `R` of `wN_2` has first layer within `C_0 R` of `w_1`. Right. This also works if `v` is central.
- Generalized affine maps: I checked that left translations and all automorphisms (also those that do not preserve `V_1`) normalize the shears. The first layer of `S_g L_b A` is `A_1 z_1 + b_1`. Right.

**Part 2.** `E(w)^-1 E(z) = w^-1 z exp((|z|-|w|)u)`, change of length at most `C_0 (|u| D)^(1/2)`. On `zN_2`: `n -> n + |zn|u` with `|zn| = O(1 + |n|^(1/2))`, proper and onto. If `E` is near `S_g L_b A`, then `A_1 = id`; `[Ax,Ay] = [A_1 x, A_1 y] = [x,y]`, because `V_2` is central, so `A = id` on `V_2`. `E(n)^-1 S_g L_b A(n) = b exp(g(b_1) - |n|u)`, of length at least `|exp(g(b_1)-|n|u)| - |b|`, unbounded. Right.

**Part 3.**
- `[X,Y] = T`. `[pT,X] = -(Xp)T`; `[(Yp)X,X] = -(XYp)X`; `-[(Xp)Y,X] = (Xp)T + (XXp)Y`. Sum: `-(XYp)X + (XXp)Y`. `[pT,Y] = -(Yp)T`; `[(Yp)X,Y] = (Yp)T - (YYp)X`; `-[(Xp)Y,Y] = (YXp)Y`. Sum: `-(YYp)X + (YXp)Y`. Both as stated.
- The 2x2 matrix of second derivatives has norm at most `2M`, so even `e^(2M|s|)` would do. Right.
- `XQ = 4x(x^2+y^2) - yt`, `YQ = 4y(x^2+y^2) + xt`. `XXQ = 12x^2 + 4y^2 + y^2/2`, `YYQ = 4x^2 + 12y^2 + x^2/2`, `XYQ = 8xy + t - xy/2`, `YXQ = 8xy - t - xy/2`; the difference of the last two is `2t = TQ`, as it must be. All `O(r^2)`.
- `XX(xl) = 2Xl + xXXl`, `XY(xl) = Yl + xXYl`, `YX(xl) = Yl + xYXl`, `YY(xl) = xYYl`. All `O(1/r)`. Right.
- `VQ = 2tp + (Yp)(XQ) - (Xp)(YQ) = O(r^3(1+log r))` and `Vr = VQ/(4r^3)`. Since the integral of `dr/(1+log r)` diverges, `V` is complete. Right.
- `x' = Yp`, `y' = -Xp`, `t' = p - (y/2)x' + (x/2)y'`. On `x = 0`: `x' = p = t' = 0`, `y' = log(1+y^4+t^2)`. Right, so `y(t) >= log(1+t^2)`.
- `|x Xl| <= r * 5r^3 / r^4 = 5`. While `r` falls from `r_0` to `r_0/2` the speed is at most `C(1+log r_0)`, so this takes longer than time 1 for large `r_0`. Hence `y' >= 4 log(r_0/2) - 5`. Right for every vertical line.

**Part 4.** The bound is part 1 of the earlier claim with `n_1 = 0`. (A) for all `m >= 1` is Pansu's theorem. (B): the case distinction is right, also for `m = 1`. I checked (B) a second way: with `J_1, J_2, J_3` the quaternion structure and the complex bilinear extension of the inner product, `rank ad v = dim span(J_1 v, J_2 v, J_3 v)`. If this is at most 1, then `J_2 v = cJ_1 v`, hence `J_3 v = J_1 J_2 v = -cv`; so `v`, and then every `J_i v`, lies on the line of `v`. A common eigenvector with eigenvalues `+-i` contradicts `J_1 J_2 = -J_2 J_1`. So the rank is at least 2. The last computation, `|F(n)_1 - F(1)_1| = (log(2+|n|) - log 2)|v|`, is right.

# 2. The questions of Xie

Compared with the exact words of version 2. The three paraphrases are faithful.

- **Question 4.1** ("Is every quasiisometry of the quarternion Heisenberg group at finite distance from a generalized affine map?"). Answered: no. "Finite distance" is the same for the Carnot and the Riemannian metric. I see no reading that saves a yes.
- **Question 4.2.** Answered: no, for both metrics that Xie allows. It does not matter whether "coarsely permutes" asks for a uniform bound, since single cosets already go to infinite distance. The one reading that is not refuted is a permutation up to a sublinear error. Xie does not ask this; for these groups it is true, by Pansu's theorem on the cone.
- **Section 3, before Remark 3.5** ("whether there exist biLipschitz maps of the Heisenberg group that map vertical lines to curves at infinite Hausdorff distance from vertical lines"). Answered: yes, in the strongest form (every line, from every line). One could still object that `P` is the identity on the asymptotic cone, so that the lines are lost only logarithmically. S1 removes this objection.
- **Question 4.3** is rightly called untouched, and the remark on Pansu's theorem is right.

# 3. Sentences that must change

**W1 (too strong; title and plain words of the claim).** In the earlier claim "rigid" means (B) alone. Part 4 needs (A) as well, and (B) => (A) is only conjectured. Also "nothing worse can happen" is not true: by part 2 a map can move points inside the fibres by much more than a logarithm.

Title:
> A quasi-isometry of a nilpotent group may carry every fibre of the commutator subgroup away from all fibres; if the asymptotic cone is rigid and has only affine biLipschitz maps, it does so at most logarithmically, and this rate occurs

Last sentence of "In plain words":
> If the asymptotic cone is rigid and all its biLipschitz maps are affine, a fibre can never drift away faster than this.

**W2 (unclear; part 4 of the theorem).** `h_1` and `|n|` are defined only for Carnot groups of class 2. Add at the end of part 4:
> Here `h_1` is the class of `h` in `H/[H,H]`, and `|n|` is the distance from 1 for a left invariant Riemannian metric. For Carnot groups one may take the Carnot metric instead; this changes `log(2+|n|)` by a bounded amount only.

**W3 (false as written; route, section 4, "These groups have no Heisenberg group ...").** A Heisenberg direct factor need not contain any nonzero vector of `V_1`. Example: in the product of three Heisenberg groups the span of `X_1+Z_2`, `Y_1+Z_3`, `Z_1` is a direct factor and meets `V_1` only in 0. Replace the sentence by:
> These groups have no Heisenberg group (of any dimension) as a direct factor: a non-central element `x` of such a factor has `ad x` of rank 1. Since `V_2` is central, `ad x = ad x_1` for the first layer `x_1` of `x`, and `x_1` is not 0. This contradicts (B).

**W4 (step without a reason; route, section 4, the complexified bracket).** After "`[e ⊗ h, e' ⊗ h'] = w(h,h') ee'`" add:
> (the bracket is equivariant under `Sp(1) x Sp(m)`, and up to a factor this is the only equivariant map from `Λ^2(E ⊗ W)` to `S^2 E`)

**W5 (missing credit; claim, "What we searched", last sentence).** The criterion used in part 3 is in print. Replace the sentence by:
> Flows of contact fields as a source of quasiconformal maps of the Heisenberg group are due to A. Koranyi and H. M. Reimann (Invent. Math. 80 (1985), 309-338, Theorem 5). That the flow is biLipschitz if the four second horizontal derivatives of the potential are bounded is stated by N. Arcozzi and D. Morbidelli (Comment. Math. Helv. 83 (2008), 101-141, https://arxiv.org/abs/math/0508474, Example 7.2).

(I read Example 7.2 with its condition (7.11). "Theorem 5" is the number that they give for Koranyi and Reimann; I did not see that paper.)

**W6 (missing credit; claim, after the list of questions).** Maps of the form of `E` have a name in recent work from Xie's group, and `F` is already in our own earlier claim. Add:
> Maps `z -> z h(z)` with `h : N -> Z(N)`, such as `E`, are called generalized shears in the dissertation of M. Alizadeh (Bowling Green State University, August 2026, Sections 6.2 and 6.3), which reports on joint work in preparation with H. Liang, X. Xie and Q. Zhou. The dissertation says that they give large families of nonalgebraic quasi-isometries; it does not mention the questions above. The map `F` and the maps `z -> z exp(y(z))` were already noted in `rigid-cone-nilpotent-groups-qi-iff-isomorphic`.

**W7 (out of date; claim, "What we searched").** Replace "We did not have a list of all papers that cite Xie's, and we did not search MathSciNet or zbMATH." by:
> Semantic Scholar lists four papers that cite Xie's: A. Naor and R. Young (https://arxiv.org/abs/2004.12522), C. Gardiner and X. Xie (J. Topol. Anal., https://doi.org/10.1142/S1793525319500316), E. Le Donne and X. Xie (https://arxiv.org/abs/1501.02391), X. Xie (https://arxiv.org/abs/1308.3027). The list is not complete: the dissertation of M. Alizadeh is missing. In the first, the third and the dissertation we looked at the places that cite Xie and found no answer; the other two we did not see. MathSciNet and zbMATH were not searched.

**W8 (vague; claim, "What is open").** "Some slowly growing function" is not a question yet: a sublinear bound is automatic. (If `|f(z_i n_i)_1 - f(z_i)_1| >= e|n_i|` with `|n_i| -> infinity`, rescale around `z_i` by `|n_i|`. A limit is a biLipschitz map of `C` that fixes 1 and moves a point of `[C,C]` out of `[C,C]`.) Replace by:
> Let `C` be a cone on which every biLipschitz map permutes the cosets of `[C,C]`. Passing to the cone gives `|f(zn)_1 - f(z)_1| = o(|n|)`, uniformly in `z`. Is it always `O(log(2+|n|))`?

# 4. Two strengthenings (optional, both checked by hand)

**S1. In the Heisenberg group the drift can be linear.** Take `p = -x r` in place of `p = -x log Q`, with the same `r = Q^(1/4)`.

- `Xr, Yr = O(1)` and the second horizontal derivatives of `r` are `O(1/r)`. So `2Xr + xXXr`, `Yr + xXYr`, `Yr + xYXr`, `xYYr` are bounded.
- `p = O(r^2)` and `Xp, Yp = O(r)`, so `VQ = O(r^4)` and `|Vr| <= Cr`. So `V` is complete, and `r >= e^(-C) r_0` on `[0,1]`.
- On `x = 0`: `x' = p = t' = 0` and `y' = r = (1+y^4+t^2)^(1/4)`. So the centre goes to `{(0,y(t),t)}` with `y(t) >= (1+t^2)^(1/4) >= |t|^(1/2)`.
- Everywhere `y' = r + xXr`, and `xXr = (4x^2(x^2+y^2) - xyt)/(4r^3) >= -r/8`, because `|xy| <= r^2/2` and `|t| <= r^2`. So `y' >= (7/8)r >= c r_0` on every orbit, and every vertical line drifts at least like `|t|^(1/2)`.

`|t|^(1/2)` is the distance in the centre, so this is the largest possible order. It answers Xie's question also on the level of the asymptotic cone, the proof is shorter than the present one, and it shows that the logarithm in part 4 really comes from the rigidity of the cone. I recommend it as the main version of part 3:
> 3. Let `N` be the Heisenberg group of dimension 3. There is a biLipschitz homeomorphism of `(N,d)` that maps every vertical line (coset of the centre) to a curve at infinite Hausdorff distance from every vertical line. The drift is even linear: the centre goes to the curve `{(0, y(t), t)}` with `y(t) >= |t|^(1/2)`. So without assumptions on the cone the logarithm in 4 is false.

**S2. The answer to Question 4.2 is no for every nonabelian `N`.** Let `N` be simply connected nilpotent of class `s >= 2`, with a left invariant Riemannian metric (or Carnot with a Carnot metric), and let `v` be in the Lie algebra of `N_(s-1)` but not in that of `N_s`. Put `F(z) = exp(log(2+|z|)v) z`. Then `[v,.]` has values in the centre and depends only on the first layer, so `w^-1 exp(cv) w = exp(cv + c[v,w_1])` as before. By the ball-box estimate (Theorem 2.3 in Xie's paper) its length is at most `C(1 + log(1+D) + D^(1/s))`. So `F` is a quasi-isometry, onto by the same homotopy. In `N/N_s` the coset `zN_s` is a point, and `F(zn)` goes to `exp(log(2+|zn|)v) z`, at distance `|exp(log(2+|zn|)v)| -> infinity` from it, since `v` is central and not 0 there. So every coset of `N_s` goes to infinite Hausdorff distance from all cosets of `N_s`. Possible sentence:
> The same map with `v` in the last but one term of the lower central series shows that the answer to Question 4.2 is no for every nonabelian simply connected nilpotent Lie group, with `i` the class of `N`.

# 5. Search for an earlier answer (16 December 2026)

Eleven web searches with names of papers, authors and standard terms, and the citation list of Semantic Scholar. OpenAlex refused the request. **No earlier answer to any of the three questions was found.** Nearest:

- M. Alizadeh, dissertation, 2026 (see W6). I read the start of the introduction (pages 1-3), Chapter 3 and Chapter 6 from page 86 on, and searched the whole text for "vertical", "infinite Hausdorff", "quaternion" and "generalized affine"; only "vertical" occurs, once, for lines in the plane. For vertical lines it gives only conjugation with the Koranyi inversion, that is, Xie's example.
- Le Donne and Xie, 1501.02391: cites Xie's paper for biLipschitz maps that do not send vertical lines to vertical lines, nothing more. Naor and Young cite it only for the word "shear".
- X. Xie, 1308.3031, Proposition 6.3 (quoted from its introduction): infinitely many dimensions of biLipschitz maps if some `ad X` has rank at most 1. Relevant for Question 4.3, not for ours.
- G. Antonelli and R. Young, 2411.00232 (vertical curves): abstract only; no biLipschitz images of lines.
- M. Mukherjee, S. Samanta, S. Thandar, 2610.13055 and K. Das, 2611.12009: abstracts only; nothing on fibres.

The journal data (J. reine angew. Math. 718 (2016), 25-38) agree with the bibliographies of Naor-Young and Alizadeh. I did not see the journal version either; its questions may differ from version 2. The sentence "somebody may have noticed them before" should stay.

Besides this report I wrote one small script, `ref/drift-grep.sh`, which prints text from the fetched PDFs. No calculation was run.
