VERDICT: no obstruction found
REVIEWER: ga-stability-referee-8
PROVER: ga-stability

Object: "Gluing a surface of genus at least 2 along its boundary to any element of a flexibly Hilbert-Schmidt stable group gives a flexibly Hilbert-Schmidt stable group", G = < H, a_1,...,b_g | w_g v = 1 >, w_g = [a_1,b_1]...[a_g,b_g], g >= 2. F denotes the free group on a_1,...,b_g.

Scope: a search for contradictions and for structural reasons why the theorem should fail. I read the main proof, the three twisted lemmas and the two cited statements with their proofs, but this is not a certification of every estimate.

## Summary

1. The strongest consequence I could test is residual finiteness (RF) of G for hyperlinear H. It is TRUE unconditionally: G is RF if and only if H is RF, for every group H and every v (proof in section A). No counterexample of this kind can exist.
2. Permanence under gluing along cyclic subgroups is false in general, also over BS(1,2). The false cases are the disc, the annulus and the Moebius band. The theorem avoids all three, and its proof uses properties of w_g that fail there (section B).
3. F_2 x F_2, property (T), property (tau) and non-RF hyperlinear groups give no contradiction (section C).
4. The degenerate cases of v and H, and the determinant condition, are handled correctly (sections D, E).
5. The presentations in the corollaries are right. The remark on soficity needs a small repair (section F).
6. I found no published result that contradicts the theorem or that already contains it. A 2026 preprint proves the weaker "very flexible" version for many of the corollary groups and should be cited (section G).

## A. G is residually finite if and only if H is

H embeds in G in all cases, so one direction is clear. Let H be RF.

**v = 1.** G = H * pi_1(S_g), RF.

**v of finite order m >= 2.** The relation forces w_g^m = 1, so G = H *_{Z/m} Gamma_m with Gamma_n := F/<<w_g^n>>. Gamma_n is the cocompact Fuchsian group of genus g with one cone point of order n; it is RF and w_g has order exactly n in it. An amalgam of two RF groups over a finite subgroup is RF (G. Baumslag). So G is RF.

**v of infinite order.** G = H *_{v = w^-1} F, with w = w_g.

*Lemma.* Let f_1,...,f_r be in F \ <w>. There are M and n_0 such that for all n >= n_0 and all integers k_1,...,k_{r-1} at distance > M from nZ, the image of z = f_1 w^{k_1} f_2 ... w^{k_{r-1}} f_r in Gamma_n is not in <w>.

*Proof.* Choose Fuchsian representations rho_n of Gamma_n converging on F to the holonomy rho of a finite-area hyperbolic structure on the once-punctured surface, with rho(w) parabolic with fixed point xi. Let p_n be the fixed point of rho_n(w), a rotation by 2 pi/n; its stabiliser is <w>. Fix a base point o and put R_n = d(o,p_n). C denotes constants independent of n and of the k_i.
- From sinh(d(o,wo)/2) = sin(pi/n) sinh(R_n) we get |R_n - log n| <= C.
- For f = f_i or f_i^-1, p_n -> xi and f p_n -> rho(f)xi, which is not xi because w is not a proper power and f is not in <w>. So the Gromov product (p_n | f p_n)_o is bounded, and d(p_n, f p_n) >= 2 R_n - C. Seen from p_n, the directions to o and to f p_n make an angle <= C/n.
- So the angle at p_n between f_i^-1 p_n and w^{k_i} f_{i+1} p_n is at least pi M/n once M is large, and their Gromov product at p_n is at most R_n - log M + C.
- Put x_0 = p_n and x_i = f_1 w^{k_1} ... f_i p_n. Consecutive distances are >= 2 R_n - C, and the Gromov products at the two ends of a segment add up to at most 2 R_n - 2 log M + C. The excess 2 log M - C is as large as we like, so by the standard local-to-global lemma in the hyperbolic plane x_r is not x_0. So z does not fix p_n. QED

*Conclusion.* Let u in G be nontrivial. If u is conjugate into H or F the claim is easy (H is RF, and Gamma_n for large n detects a given element of F). Otherwise take a reduced form with H-syllables h_i not in <v> and F-syllables f_i not in <w>. Let M, n_0 be good for all the finitely many blocks of consecutive F-syllables. Choose a finite quotient P of H in which v has order n >= n_0 and all the finitely many nontrivial elements h_i v^m, |m| <= M, survive. If the image of h_i is in the image of <v>, it equals v^k with k at distance > M from nZ. Absorb such syllables into the neighbouring F-syllables. By the lemma the resulting blocks are not in <w>, so u has a nontrivial reduced form in P *_{Z/n} Gamma_n. This group is RF. QED

Remarks.
- The proof works for g = 1 too, if v is not 1.
- It does not need <v> to be separable. Test case: H = BS(1,2) = <a,t | t a t^-1 = a^2>, v = a, which is HS-stable (Levit-Vigdorovich, Corollary D). Here y = t^-1 a t satisfies y^2 = a, a has odd order in every finite quotient, so y lies in the closure of <a>, and <a> is not separable. G is still RF.
- The same covers v conjugate to a proper power of itself, lamplighter, polycyclic and virtually free H.
- Consequence: gluing never turns an RF group into a non-RF group. Free products and direct products with RF amenable groups do not either. So the theorem, combined with these known permanence results, cannot produce a non-hyperlinear group. That removes the main "too good to be true" worry.
- Limits of this check: flexible HS-stability is stronger than RF. It also asks, for instance, that every trace of G that factors through a matrix ultraproduct is a limit of finite-dimensional traces. I have no independent proof of that for G.

## B. Where cyclic gluing really fails

With H = BS(1,2), Z or F_2, all HS-stable, the following are hyperlinear and not RF, hence not flexibly HS-stable.
- **Disc** (adding the relation v = 1): F_2/<<r>> = BS(2,3).
- **Annulus**: gluing its two ends to a^2 and a^3 in H = Z gives BS(2,3). Gluing its ends to a in two copies of BS(1,2) gives the double over <a>: the square roots y, y' of a in the two copies agree in every finite quotient, but not in the double.
- **Moebius band**: < BS(1,2), x | x^2 = a >. In a finite quotient y is in <a>, so [x,y] = 1 there. But [x,y] is reduced of length 4 in the amalgam.

So any proof must use more than "H is stable and the edge group is Z". This one does:
- step 2b changes A_1, A_2 inside the commutant without changing the commutators;
- the attachment lemma rotates inside the commutant of B_1 and uses a_2, b_2 for the shift;
- the surgery closes the new block with a second commutator.
None of this is available for the disc, the annulus or x^2. The surfaces that the RF obstruction excludes are exactly those with non-negative Euler characteristic. For the other surfaces the argument of A should carry over (boundary subgroups form a malnormal family; I did not write this out). The theorem, with genus >= 2, is well inside the safe range. The method also visibly breaks at g = 1 (steps 2b and the surgery need a second handle), as the statement admits.

## C. Known obstructions

- **Property (T), (tau).** Killing H gives a surjection from G to Z^{2g}. So G never has either property.
- **F_2 x F_2.** It is not flexibly HS-stable (Ioana, Theorem B). If K = F_2 x F_2 is a subgroup of G, then K fixes a vertex of the Bass-Serre tree: if an element of one factor were hyperbolic, a nonabelian subgroup of the other factor would fix its axis pointwise, but edge groups are cyclic. Vertex groups other than conjugates of H are free or Fuchsian or surface groups, so K lies in a conjugate of H. If K is a (virtual) retract of G, it is a (virtual) retract of H. No new obstruction appears. (Whether a virtual retract F_2 x F_2 is an obstruction at all is not known to me; a retract is.)
- **H = F_2 x F_2.** If v is a product of g commutators in H (for example v = 1), H is a retract of G, so G is not flexibly HS-stable. The proof uses the stability of H exactly once, in step 1, for the representations q_n. After that nothing about H is used. What is really proved is the relative statement: an asymptotic homomorphism of G is flexibly close to homomorphisms as soon as its restriction to H is. This is consistent with Ioana's theorem.
- **Relative property (T).** Z^2 x| F_2 is an amalgam of two amenable groups over Z^2 and is a known bad example; the edge group there is not cyclic, and the surface vertex is absent. No conflict.
- **Amenable groups.** An amenable retract of G that is not virtually cyclic is a retract of H up to conjugacy (edge groups are cyclic and malnormal in the surface vertex group). So amenable groups that are not HS-stable do not appear from stable H.

## D. Degenerate cases

- v = 1: G = H * pi_1(S_g). Correct, given the surface group case.
- v of finite order, H finite: G = H *_{Z/m} Gamma_m. No conflict; in the proof Om_n is just a unitary of order m.
- v central, H abelian (H = Z^k, any v, primitive or not), Heisenberg group with central v: G is RF by A. The proof never needs v to be primitive or non-central.
- H = Z or F_r with v primitive: G is free. Consistent.
- H flexibly HS-stable with only trivial finite-dimensional unitary representations: then every asymptotic homomorphism of H is asymptotically trivial, i.e. H has no nontrivial hyperlinear quotient. Asymptotic homomorphisms of G are then those of the surface group, and the theorem reduces to the surface group. True, not contradictory. As far as I know it is open whether such nontrivial H exist (H would be non-hyperlinear). An infinite hyperlinear H with only trivial finite-dimensional representations is not flexibly stable, so the hypothesis fails.
- H not finitely presented is harmless: only homomorphisms q_n of H are used.

## E. Determinant and winding number

- det w_g(T) = 1, so an exact solution needs det r(v) = 1. The proof adds to q_n the character h -> det q_n(h)^-1. This is a homomorphism of all of H, so it is legitimate for every H and v, and costs one dimension. The added character need not extend to G by itself; only the sum has to have determinant 1 at v. This is correct.
- It uses d_n -> infinity, which is proved in 0(b); the bounded case is covered by a limit point.
- Example that shows the step is needed: H = Z/2 = <v> and s_n(v) with an odd number of eigenvalues -1.
- Winding: Tr arg W lies in 2 pi Z and could be nonzero. The surgery lemma moves it to the small-rank part (rank <= C h^-1 D d), also when W has no large-deviation part (then |t| >= 2 pi, and the bound r_1 <= 2|t|/h is right). The Newton step keeps it 0. No assumption on Om except det Om = 1 is used. I found no gap here.

## F. Corollaries and remarks

1. Free products: right; adding trivial representations to equalise dimensions is fine.
2. Several boundary circles: the presentation with H * F_{n-1} and v = v_1 t_2 v_2 t_2^-1 ... is right (one stable letter for each boundary circle after the first).
3. Orbifold groups: presentation right. "Genus at least 2" refers to the underlying surface. Hyperbolic orbifolds of genus 0 and 1 are not covered, as the statement says.
4. N_k = S_2 # N_{k-4} for k >= 5: right.
5. One-relator groups: right. The condition that u avoids the letters a_i, b_i is essential: < a,t | [t, a[a,t]^-2] > has a commutator relator and retracts onto a Baumslag-Solitar group (Wang-Zhang, arXiv 2607.21493). The groups in the corollary are RF by A.

Problems, all minor:
- (F-a) The remark on soficity speaks of "the amalgam G". For v of finite order m, G is not an amalgam of H and F but H *_{Z/m} Gamma_m, and for v = 1 it is H * pi_1(S_g). G is hyperlinear in all three cases when H is, so the conclusion holds, but the cases should be named.
- (F-b) That remark derives RF of G from the theorem. RF of G is equivalent to RF of H with no stability at all (section A). I suggest replacing the remark by: "G is RF iff H is, and hyperlinear iff H is. So the theorem gives no new information on hyperlinearity."
- (F-c) The remark that H can be enlarged so that a given element becomes a product of two commutators should say that H embeds in G. This is true in all three cases.
- (F-d) "What it does not say" should also list the hyperbolic non-orientable surfaces N_3 and N_4, which Corollary 4 leaves out.
- (F-e) A sentence that gluing a disc, annulus or Moebius band does not preserve flexible stability (examples in B) would show why the hypothesis on the surface matters.
- (F-f) The literature context is missing; see G.

## G. Literature (searched on 15 December 2026)

One of the two search services was unavailable, so I used ordinary web search, plus full text or abstracts of the main papers. Absence of a hit is not proof that a result does not exist.

- Lazarovich-Levit-Minsky, arXiv 1901.07182: surface groups are flexibly stable in PERMUTATIONS. Not the HS statement.
- Fournier-Facio and Willett, arXiv 2603.18456 (March/April 2026), Theorem 1.2 and Corollary 7.12: VERY flexible stability (no bound on D_n/d_n), also for the normalised HS norm, for fundamental groups of manifolds of dimension at most 3, virtually free-by-cyclic groups, limit groups, one-relator groups with torsion, negative immersions, centre or small cancellation, and chordal right-angled Artin groups. This covers Corollaries 3 and 4 and probably many cases of 5 in the very flexible sense. The new content of the manuscript there is D_n/d_n -> 1. It should be cited. They also say that preservation of the local lifting property by amalgams over Z seems open; the manuscript does not claim it.
- Gerasimova-Shchepin, arXiv 2305.08720: flexible stability of amalgams and HNN extensions over finite almost normal subgroups, and of doubles over finite subgroups. Nothing over infinite cyclic subgroups.
- Spaas, arXiv 2603.02058: chordal right-angled Artin groups are HS-stable; the pentagon Coxeter group is listed as open. Consistent with the manuscript's disclaimer.
- Ioana, arXiv 2108.09589, Theorem B: F_k x F_m is not flexibly HS-stable for k, m >= 2.
- Levit-Vigdorovich, arXiv 2206.02268: BS(1,n), lamplighter groups and others are HS-stable (test cases above).
- Eckhardt-Shulman, arXiv 2207.01089: for amenable groups flexible and strict HS-stability agree, and very flexible stability is maximal almost periodicity.
- Hadwin-Shulman, arXiv 1706.08405: one-relator groups with nontrivial centre are HS-stable.
- I found no result, positive or negative, on flexible (D_n/d_n -> 1) or strict HS-stability of closed surface groups of genus at least 2, of cocompact Fuchsian groups, of N_k with k >= 3, or of amalgams over infinite cyclic subgroups in general.

## What this report does not establish

It does not certify the proof. While reading for structure I checked the algebraic identities (derivative of the word with the fixed factor, the commutator computation in the surgery and the attachment), the ultraproduct step 2 and the dimension count in step 6, and found no error; the constants in the iteration were only checked for order of growth.
