VERDICT: correct
REVIEWER: op-convex-referee-17
PROVER: op-convex

A fresh reader saw only the statement, the cited result and the proof, and was given no opinion about them. One round. The remarks E1 to E6 below, all on wording, are repaired in the present version. The reader did not see the repaired text.

The proof is correct and complete, given the two quoted results (a) and (c) of [[op-kalai-mirror-polytopes]] and standard facts on Coxeter groups and regular polytopes. I found no serious error. The six remarks E1-E6 are wording only. All checks were done by hand; no script was run. I did not check the two quoted results themselves.

## What was checked, and how

**Formula (2) and r.** Different faces have disjoint relative interiors, so different centroids. A W-orbit meets D in exactly one point, and the stabiliser of b is W_{S\N}. So the orbit lengths are q(N), and only P has centroid 0. An isometry that preserves the ray of ω_a fixes ω_a, so r = Σ q({a}). Correct.

**Lemma 1.** Recomputed <v,x> - <v,s_a x> = 2 v_a x_a/|α_a|². The case x_a < 0 contradicts uniqueness of the nearest point. The cases x_a > 0 and x_a = 0 for y_a are complete. <y,x> > 0 follows from εy in P. Correct.

**Lemma 2.**
- (a) The fixed space of W_{S\{a}} is the line of ω_a, and the maximum of ω_a on P is positive. Correct.
- (b) Correct; the inclusion is strict because p_k and p_l lie on different rays. So arrows in both directions between k and l are impossible.
- (c) The nearest point is continuous in z. The coordinates outside {k,l} vanish because x_a, y_a >= 0 have sum 0. The end values 0 and 1 are right, and the intermediate value theorem gives both products positive. The sign argument for b_k, b_l > 0 is right. If both products vanish, the four sign cases leave exactly k → l or l → k, because x and y are not 0. It also holds in rank 2.

**Lemma 3.** The projections u_a, a != l, are the dual basis for W_{S\{l}} in the span of its roots. From k → l one gets p_k = p_l + c_k u_k, because p_k - p_l is orthogonal to ω_l. Also <ω_m,u_k> = <u_m,u_k> > 0. Correct.

**Section 2, both directions.** Equality gives arrows between all pairs, so n different proper faces in a chain, so a complete flag. Its cone is D. The cones wD cover V, so another flag, whose cone has nonempty interior, cannot exist. A symmetry fixing a flag fixes a basis, so W is the whole symmetry group. The converse uses only the standard chamber fact. In rank 1 the segment has 3 = 1 + r faces. For reducible W equality is not claimed (a rectangle has 9 faces, 1 + r = 5).

**Lemma 4.** Three pairwise arrows always contain a path a → b → c, whether or not they form a cycle. The path in the tree from a to c avoids the arm of b. Correct, also for D_4, where all arms are single nodes. Arrows in both directions would do no harm, and are excluded by Lemma 2(b).

**D_n.** Σ_{k<=n-2} 2^k C(n,k) + 2·2^{n-1} = 3^n - 1 - n2^{n-1}. The three pairs have stabiliser A_{n-2}, so q = n2^{n-1}. For D_4: 1 + r = 49, q = 32, sum 81. Correct.

**E_6, E_7, E_8.** With |W| = 51840, 2903040, 696729600, the orbits of single nodes 1,2,3,... are:
- E_6: 27, 72, 216, 720, 216, 27; sum 1278.
- E_7: 126, 576, 2016, 10080, 4032, 756, 56; sum 17642.
- E_8: 2160, 17280, 69120, 483840, 241920, 60480, 6720, 240; sum 881760.

Parabolic subgroups for the pairs:

| pair | E_6 | E_7 | E_8 |
|---|---|---|---|
| {1,2} | A4: 432 | A5: 4032 | A6: 138240 |
| {2,3} | A1A3: 1080 | A1A4: 12096 | A1A5: 483840 |
| {2,5} | A3A1: 1080 | A3A2: 20160 | A3A3: 1209600 |
| {1,5} | A3A1: 1080 | A3A2: 20160 | A3A3: 1209600 |
| {3,5} | A1A2A1: 2160 | A1A2A2: 40320 | A1A2A3: 2419200 |
| {2,6} | A4: 432 | | |
| {1,6} | D4: 270 | | |
| {3,6} | A1A3: 1080 | | |

All agree with the table. The case distinction for the sets 𝒬 is complete: the costs are at least 1512, 1944 and 2430 for E_6 against 1512, and 20160 > 16128, 1209600 > 622080. The totals 2791, 33771, 1503841 are right.

**Lemma 5 and the lists of J.** The fact on <y,wv> = <y,v>, the reduction to the component of k, the coordinates of b_J, and the recovery of J from b_J are correct. The list for k = n contains every connected J != S with n in J, and the N(J) are right. The list of ten sets for E_6, k = 2, is complete and right. The results agree with the known f-vectors:
- 2_21: 27, 216, 720, 1080, 648, 99.
- 3_21: 56, 756, 4032, 10080, 12096, 6048, 702.
- 4_21: 240, 6720, 60480, 241920, 483840, 483840, 207360, 19440.
- 1_22: 72, 720, 2160, 2160, 702, 54.

**Section 5.** The list of groups containing -1 is right. For p odd, W and -1 generate I_2(2p), so 4p + 1 is right. -w_0 exchanges 1,6 and 3,5 and fixes 2,4. I checked rows 1 and 3 of the inverse Cartan matrix of E_6, (4,3,5,6,4,2)/3 and (5,6,10,12,8,4)/3, by multiplication with the Cartan matrix; rows 6 and 5 follow by symmetry. All eight possible arrows are excluded (4/3 > 2/3, 10/3 > 8/3, 5/3 > 4/3). The sum 1279 + 270 + 2160 + 1080 + 1080 = 5869 is right. Consistency of the quoted result: w(2) = 3, w(3) = 13 = 4·3 + 1 (A_2 = I_2(3), hexagon), w(4) = 27 (A_3 with -1 is B_3).

**Section 6, both directions.** q(N) is the product of the q for the components, so equality forces c_N = 1 for the admitted N and 0 for the others. The bijection to the faces of P ∩ V_i and the count 1 + r_i are correct, also if there is only one component or if components have rank 1.

**Attempts at counterexamples.** All agree with the lemmas:
- Cube and octahedron under B_3: 27 faces.
- Cuboctahedron under B_3: arrows 2 → 1 and 2 → 3, none between 1 and 3, c_{1,3} = 1 (the 24 edges), 27 + 24 = 51 faces.
- 24-cell under D_4: 24 + 96 + 3·32 + 3·8 + 1 = 241.
- 4-demicube (16-cell) under D_4: 81.
- 5-demicube under D_5: 403 >= 243.
- Triangular prism under A_1 × A_2: 21 = 3·7.

## Errors (all wording only, none serious)

**E1. Lemma 2(a).** "The only face with centroid on the ray of ω_a": P has centroid 0, the end point of the closed ray. Repair: say "on the ray without 0" or "the only proper face".

**E2. Lemma 5, "The centroid b_J of F_J is the average of wω_k".** No reason is given. Repair: the centroid and the average are both fixed by W_J and both lie in ω_k + span(α_j, j in J), and this affine space contains only one point fixed by W_J.

**E3. Lemma 5, use of (2).** It is not said that P_k has interior points. Repair: the span of Wω_k is a nonzero invariant subspace, so it is V, and the average of the orbit is 0.

**E4. Section 6, the bijection.** The reasons are very short. Repair: for a face G of P ∩ V_i take a point of its relative interior and the face F of P with this point in its relative interior; then F is preserved by W' and F ∩ V_i = G. Different F have disjoint relative interiors, which gives injectivity. Add that the W-orbit of a face with centroid in V_i stays in V_i, and that q({a}) is the same for W and W_i.

**E5. Statement (c).** For A_1 the "exception" is none: w(2) = 3 is the value in (b). The number stated is still right.

**E6. Ranges.** p >= 3 for I_2(p) and n >= 2 for B_n are not written. For p = 2 the entry 2p + 1 would be false (least number 9), but that group is reducible, so the word "irreducible" already excludes it.
