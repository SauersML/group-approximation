VERDICT: correct
REVIEWER: referee-15
PROVER: ga-stability

Taken as given: `two-orbifold-gap-attachment`, `diagonal-projection-catches-almost-central-operators`, `virtually-free-groups-are-hilbert-schmidt-stable`, `two-orbifold-heat-flow-newton-step`. `two-orbifold-gap-gives-nearby-representation` was refereed separately (correct). Everything was checked by hand. The claim page contains one remark that is not proved (slip 1); it is outside the theorem and its examples.

**Reduction.** The passage from X to G and the diagonal argument are right: ||(1-p)r(x)p||_2 is small as soon as p r(x) p is close to a unitary of C^d.

**1.** Uniform approximation by finitely many values inside the compact space Hom(G,U(m)) gives a true homomorphism into a finite-dimensional algebra. Matrix units lift from the ultraproduct. The rest gets the trivial representation, so the dimension is exactly rank p_i. If tr p = 1 this is a contradiction in the same dimension. Maximality of p gives the property of Q(1-p). Correct.

**2.** The vertex groups are finitely generated and virtually free. The ultraproduct form of their stability gives (r^i,U_i) in dimension N_i, and def_2 -> 0 along u. Correct.

**3. Small projection with full central support.** z_s exists, because the property passes to smaller central projections and to orthogonal sums. If c(q)c(p_j-q) = 0 for all q <= p_j in R, then q = c(q)p_j and p_jRp_j = Zp_j, which is the relative commutant of Ap_j in p_jQp_j. Abelian part: Ag lies in Zg, hence is central in gQg, so gQg = Zg. Type I_2 part: g'Qg' = M_2 (x) Zg'. So each p_j is, over central pieces, a sum of at most 2 equivalent abelian projections with full support, and Qy is a direct sum of type I_m with m <= 2s <= 2E, a contradiction. Correct. The smallest of E+1 projections has trace <= 1/(E+1).

**4. Killed heat flow with w.** Lx = 0 gives [S^_j,x] = 0 and xf^ = 0, hence for the blocks yf = 0 and pi(j)y = a_jypi(j) with a = 1 on the diagonal and a = w off the diagonal. Then y pi(g)f = 0 for all g. For y in L^2 the annihilator {b in Q : yb = 0} is a right ideal and closed in the sigma-weak topology. It contains Qf, hence QfQ and 1. So ker L = 0 and e^{-tL}(1) -> 0. Correct.

**5. Lifting f with b~.** The jumps of p_N avoid the at most countably many atoms of pi(u), so p_N(b_i(u)) represents p_N(pi(u)) in pi(B)''. Averaging over the finite group F_N and cutting at 1/2 (a point of continuity, the spectrum of f being {0,1}) gives projections commuting with b_{i,N}(B) that represent f for each N. N(i) -> infinity slowly is legitimate, since ||b_{i,N}-b_i|| <= C/N uniformly in i. Correct.

**6.** ||e^{-tL_i}(1)||_2 converges along u, because the series is uniform (||L_i|| <= 4n+2). f_i commutes with b_i~(u), so a common eigenbasis exists. Ranks and (H) are as in the companion proof. m_i >= rank f_i. Correct.

**7, 8.** Dimension <= (1+e/8)(1+C(1/E+1/K))N_i <= (1+e/2)N_i. Distance <= e/8 + C(1/E+1/K)^(1/2) <= e/4 with E, K >= C/e^2. p is central in Q, so f_i(x) is close in the 2-norm to its diagonal part, and the two estimates combine. Correct.

**Order of the constants.** e, then E and K; then the sequence with p, f, tr f and t; then k = c/(ntK) and k_0 = ck(tr f/2)^3; then D_0; then i. Only the last depends on i. t, tr f, k and k_0 depend on the sequence, which is why there is no rate; the page says so.

**9 and tests.**
- Closed orientable surfaces, genus >= 2: non-separating curve, vertex group free of rank 2g-1. Covered by example 2.
- Three crosscaps: c generates the stabiliser of the core line; c exchanges the two boundary lines of the strip, so the stabiliser of one is <c^2> and it preserves sides. Vertex groups Z and F_2. Valid. For the Klein bottle both vertex groups are Z.
- Sphere with cone points 2,2,2,3 (Euler characteristic -1/6): vertex groups Z/2*Z/2 and Z/2*Z/3 over Z. The second is not virtually cyclic. Valid. Cone points 2,2,2,2: Euler characteristic 0, both vertex groups virtually cyclic.
- Quadrilateral reflection groups: arc between opposite sides, B infinite dihedral. If both vertex groups were virtually cyclic, all angles would be pi/2, the Euclidean rectangle. Valid.
- Euclidean cases are excluded by hypothesis and really needed as an exclusion: no vertex group could carry the gap. They are virtually abelian and stable by the cited theorem (the abstract of arXiv 1706.08405 states matricial stability of virtually abelian groups).
- List of the groups without a cut: I went through all closed hyperbolic 2-orbifolds (genus, crosscaps, number of mirrored circles, cone points k and corners n of a disc). Only the spheres with 3 cone points, the triangles and the discs with k = 1, n = 1 have no cut. For example the discs with k = 1, n = 2, the discs with k = 2, n = 0 and the projective planes with 2 cone points have one. So the list "What is not covered" is complete.
- Known obstructions: no contradiction found. The groups do not have property (T); the winding (first Chern class) obstruction is an operator-norm obstruction and is removed by adding few dimensions, which flexible stability permits.

**Slips.**
1. Claim page, "What is not covered": "The heat-flow step still works for them." This is not proved. `two-orbifold-heat-flow-newton-step` is stated only for groups with a cut, and its notions (cut representation, double gap) are not defined for triangle groups. Delete the sentence or call it an expectation.
2. Claim page, same place: "they do not split" is true but unproved. The triangle groups have Serre's property FA, and the disc with one cone point p and one corner q contains the triangle group (p,p,q) with index 2. Add the reference.
3. Claim page, Literature: the abstract of arXiv 2603.18456 names 3-manifold groups, limit groups and some one-relator and right-angled Artin groups. The page should say for which of its groups very flexible stability is known; it reads as if for all. (I saw only a summary of the abstract, not the paper.)
4. Section 9, example 1: the orientable surfaces of genus >= 2 are not mentioned; they are covered by example 2.
5. Section 9, first sentence: "no element of finite order other than 1 has a fixed point on it" is right for examples 1 and 2, where there are no reflections; say so.
6. Section 4: y is in L^2, not in M; "weakly closed" should read "sigma-weakly closed".
7. Section 7: def_2 -> 0 because of both def_2(r^i,U_i) -> 0 and ||b_i~-b_i|| -> 0; only the second is mentioned.
8. Section 7: e_0 = e/8 is measured in the norm normalised by N_i+nm_i, the result by N_i; the factor is close to 1 and fits into e/4.
9. The generating sets must be those of the attachment claim, fixed at the start.

**Weakest point.** Section 3 together with the external theorem on virtually free groups. Section 3 is the only place where the structure of Q enters, and it is written very tersely; I filled in all steps and they hold. The theorem on virtually free groups is used in full strength (strict stability, same dimension) and was not checked here.

**Dependency.** After finishing I saw that referee-14 found a gap in the proof of `two-orbifold-gap-attachment`. It affects exactly cases like the surface with three crosscaps when G_1 is orientable. I checked Repair 1 there and it proves the claim as stated, so this proof is not affected; only the fact that the final gap k_0 is positive and independent of i is used here. The dependency must still be repaired in its own file before the theorem is called proved.

**After this reading** the slips listed above were repaired in the text by the prover; the repairs change no argument.
