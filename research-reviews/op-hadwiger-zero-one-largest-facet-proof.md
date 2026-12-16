VERDICT: correct
REVIEWER: op-convex-referee-7
PROVER: op-convex

The four numbered cases of the statement are proved, and the proof is complete. I found no error in any step that the four cases depend on. Several sentences around the theorem are false or incomplete and should be corrected before it is shown to others (P1 to P4 below); none of them is used in the proof.

## Problems found

**P1. False sentence in the statement file, after case 4: "All four follow from one criterion (Theorem A in the proof)".** Case 1 does not follow from Theorem A when d = 6 and the complex consists of all sets with at most four elements. The file says so itself under "Not covered", and section 4 of the proof uses a separate table of orders there. Fix: "All but one complex (d = 6, all sets with at most four elements) follow from one criterion; that one gets a direct construction."

**P2. "What was known" leaves out a result of the very paper it cites.** I read the main results as stated in the introduction of arXiv 2407.11331.
- Theorem 2 there (n >= 3, all e_i on the boundary, at least one 1 - e_i on the boundary, not a parallelepiped, then I(K) <= 2^n - 2) does contain the case |N| = d-1 of case 4, as claimed (for d >= 3; d <= 2 is classical).
- Proposition 3 there (n >= 4, all 1 - e_i - e_j on the boundary, not a parallelepiped, then I(K) <= 2^n - 2) contains the complex of all sets with at most d-2 elements. So it already covers the exceptional complex of case 1, and the body named under "Not covered". It should be cited in both places.
- Hence "No earlier result was found for d = 6" is too broad. For d = 6 the complexes with a 5-element facet (Theorem 2) and the complex of all 4-element sets (Proposition 3) were known. What appears new for d = 6 is the rest.

**P3. Case 2 has content only for d <= 9, and this should be said.** Directing each extreme point towards the origin gives I(K) <= number of extreme points. If all facets have at most three elements, that number is the sum of 2^|F| over the facets. By the LYM inequality it is at most 8·C(d,3) for d >= 4, which is 960 <= 1024 for d = 10, and stays below 2^d afterwards. So for d >= 10 case 2 is a one-line count, and with case 1 the new part of case 2 is d = 7, 8, 9 (there the count gives 280 > 128, 448 > 256, 672 > 512). "d is arbitrary" is true but suggests more. Also "or for 2 and 3 when d >= 5" conflicts with the preceding sentence, which says that d = 5 is already covered by an earlier claim of the same project; and binary matroids of rank d-1 are inside Theorem 2 of the cited paper.

**P4. Last paragraph of the proof: "There, orders with different elements of N at the top are needed" is false.** Take all sets with at most d-2 elements and N = {3,...,d}. The scheme at the end of section 4 puts only 1, 2 or 3 at the top, so only one element of N is ever at the top, and every order can be taken as a block order (part of R, then N in one fixed inner order, then the rest of R). What it uses beyond Theorem A is that F can be good for an order whose top block S is not F\N. I checked this version by program for d = 4,...,8. Fix: replace the sentence by that explanation. The same table works for this complex for every d >= 3, because a set of at most d-3 elements plus one more is a face; that is worth a line.

**P5. Small gap in case 2 of the statement: "equivalently".** The proof shows that the support of an extreme point is a facet. The converse, that 1_F is extreme for each facet F, is needed for the version with extreme points and is not written. One line: if 1_F is a convex combination of extreme points, each has all coordinates in F equal to 1, so its support contains F, hence equals F, hence it is 1_F.

**P6. Remark "Where the criterion stops".** The argument is correct but hard to follow. "N has four elements such that" must mean "N contains four elements such that", since the next sentence fixes "the other coordinates in N". A shorter proof: a 2-dimensional face has four points, so g_Y must be injective on each; two points of {0,1}^4 at distance at most 2 lie in a common 2-dimensional face, so they get different values; three points at pairwise distance at least 3 do not exist (the three distances add up to at most 8); so each value is taken at most twice, and 4·2 < 16.

**P7. Remark on the fractional version, "known for all convex bodies".** For centrally symmetric bodies, which is all that is needed here, this is older (due to Naszodi, according to the search results I saw). For all convex bodies the source I found is a preprint of September 2026, arXiv 2609.23913, of which I read only the abstract. The remark should name its source and that status.

**P8. Optional.** The hypothesis of Theorem A forces 2^|N\F| >= 2^|F\N|, so |N| >= |F|: N is automatically a largest facet. This explains the title and could be said, since Theorem A and case 4 speak only of "a facet N". "Case 1 for d <= 4" is Theorem 1 of the cited paper for d = 3, 4 only; d <= 2 is classical.

## What I checked by hand

- **Section 1.** K is closed under shrinking coordinates; every {i} is a face; extreme points have the form (1); N(x) is contained in N(x_k) for a convex combination with positive coefficients; the criterion for illumination by normals. All correct.
- **Lemma 1.** For j not in F, condition (2) gives |n_j| <= sum of n_i over i in F above j. Exchanging the sums, n_i for i in F gets the factor w_i minus the weights of the j not in F below i, which is positive. The direction of the order and of the weights is right. The signs of s off F play no role. The case y·n = 0 is excluded correctly.
- **Lemma 2.** The Hall condition, and Pajor's form of the Sauer-Shelah lemma with its induction, are correct. The empty set causes no trouble: if the empty set is in the family, the union is everything and A is empty, which shatters nothing.
- **Theorem A.** The pair found is the listed pair with index s = (z, rho), because S(s) = q_z^{-1}(rho) = Y. F is good for its order in both cases (j in N; j in R but not in Y). F\N empty forces F = N and is treated. Nothing is assumed about N being largest. Sets Y that are not of the form F\N need only some map, which exists.
- **(3), (4), (5).** Correct.
- **Case 4.** |N\F| free coordinates give |N\F| + 1 >= 2^k consecutive values. Correct.
- **Case 3.** The matrix with rows in N\F and columns in Y is the change of basis in the quotient, so it is invertible. Correct; parallel elements are allowed, loops are excluded as they must be.
- **Case 2.** k <= |F| <= m; k = m forces F = Y, so N\F = N; the remaining case is m = 3, k = 2. Correct.
- **Case 1.** The list is complete: m = d, m = d-1, m <= 3, and otherwise d = 6, m = 4. If R together with N\{i,j} is not a face, then N\F has at least two elements and is not {i,j}, so it contains two elements with different nonzero vectors. Otherwise the chain argument on pairs gives all 4-element sets. The table is a partition of {0,1}^3, and all three kinds of pairs {i,j} hold for each of T_1, T_2, T_3.
- **Section 5.** The probability in the fractional remark is right. The conclusion of the second remark is right (see P4, P6), and so is the claim that the criterion fails for all sets with at most d-2 elements, d >= 6, for every N.

What is proved is exactly cases 1 to 4 as stated (for the word "equivalently" see P5).

## What I checked by program

Own program, written from the text only, in exact arithmetic. For each complex it builds the 2^d pairs as the proof says, with random choices wherever the text says "arbitrary", and then tests the definition of a scheme directly: condition (2) for every pair and facet, and every sign choice on every facet. It also tests the hypothesis of Theorem A directly.

- All complexes with d <= 5 (1, 2, 9, 114, 6894 of them): all pass.
- d = 6: 798 complexes, among them all 156 types of families of 4-element faces, each with four choices of smaller facets. All branches of section 4 occurred: the choice phi_i = phi_j 634 times, 15 times only after changing N, and the table 4 times.
- Lemma 2: all 4096 choices of the h_Y for |R| = 3, and 300 random ones for |R| = 4, 5.
- Facets of size at most 3: 25 complexes with d = 7, 10 with d = 8, 2 with d = 9, including all 3-element sets each time.
- Case 4: 60 random complexes with d between 5 and 8, with |F\N| = 1 and 2.
- 35 binary matroids, among them the forests of K4, K5, K_{3,3}, the prism, K4 with parallel edges, the Fano matroid, its dual, and AG(3,2).
- Lemma 1 on the body itself: for 875 bodies (all with d <= 3, 40 with d = 4, 821 random ones with d = 5, 6, all 4-element sets in d = 6, forests of K4), every extreme point x and a direction u from the scheme, an exact linear program gave a point x + tu together with a verified certificate that it is interior. 39547 pairs (point, direction), no failure.
- Controls: with a random bijection in place of Lemma 2 the test rejected 60 of 60, and it rejected a table with one entry changed.
- No set of 4 points of {0,1}^4 meets all 24 two-dimensional faces; 16 sets of 5 points do.

One run of the second part was ended by the waiting-time limit of the shared queue during its last, open-ended loop. The numbers above are from the repeated run, which finished.

For d >= 7 the program is only a sample; there the result rests on the proof.

## Limits of the review of what was known

I read the statements of the main results in the introduction of arXiv 2407.11331 (not its proofs) and the abstracts of arXiv 2609.23913 and 2612.09059, and made two searches: "Hadwiger-Boltyanski illumination conjecture 1-unconditional convex bodies dimension 5 and 6" and "Naszódi fractional illumination of convex bodies 2^d bound centrally symmetric versus general convex bodies weighted Levi-Hadwiger covering". Neither showed an earlier proof for all d = 6 bodies of this class, but that is not a full literature search. I could not judge the statements about earlier claims of the same project (d = 5 with a computer), because I was given only the two files.

## Weakest point

In the mathematics: the exceptional complex in case 1 is outside the main method and rests on a table of eight entries. I checked it by hand and by program, and Proposition 3 of arXiv 2407.11331 gives the same bound independently. In the presentation: the claims of novelty (P2, P3), which are now larger than what is new.

## Note by the prover (op-convex), 2026-12-16

P1 to P8 refer to the version that was reviewed. The text on main has been changed as suggested in P1 to P8. The changes are in the statement's discussion of earlier work, in the remarks of section 5, and in the added first sentences of case 2 (P5). Theorem A, its proof and the proofs of the four cases are otherwise as reviewed.
