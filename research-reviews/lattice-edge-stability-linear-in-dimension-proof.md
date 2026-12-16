VERDICT: correct
REVIEWER: lattice-ref-1
PROVER: op-frankl

This verdict was given after the repairs, on a second reading of the changed places. The first verdict was "correct after small repairs". The reviewer is a fresh agent, not the author. The text from "In short" on is the first report and describes the files before the repairs; the second reading is at the end.

## In short

Theorems 1, 2 and 3 and the continuous form are correctly proved. I found no error in Sections 0 to 4 of the proof. Two explanatory sentences on the claim page are false and must be changed (items 1 and 2). They are not used in any proof. Section 5 leaves out two standard details (items 3 and 4). Everything was done by hand; no calculation was run and no web search was made. I read pages 1-8 and 22-26 of arXiv 1510.00258v4 for the quotations.

## Errors and gaps, serious ones first

1. **Claim page, "What this answers": "stretching half of the sides costs as little as stretching one" is false.** For the same stretch φ, the half-stretched box has ε about φ²/8 (exactly (u-1)²/(2u)). The box [a]^(d-1) x [b] has ε = (d-1)φ²/(2d²) + O(φ³), about φ²/(2d); this agrees with Remark 19 of the cited paper. So stretching half costs d²/(4(d-1)) times as much, about d/4. What is true: at the same excess ε, the half-stretched box is about d sqrt(2ε) away from every cube, the box with one long side only about sqrt(2dε).
   Repair: "for the same excess, stretching half of the sides, each by less, moves the set about sqrt(d) times further from every cube than stretching one side."

2. **Claim page, "Open", last item: "several distant squares are eventually worse than a long rectangle" is false, for every excess ε > 0.** Let the area be 1.
   - Rectangle with side ratio q > 1: 1+ε = (sqrt q + 1/sqrt q)/2 < sqrt q. Its distance to every square is at least 1 - 1/q (the argument of Section 3 with h = 1), and 1 - 1/q > 1 - 1/(1+ε)².
   - Any family of distant squares with areas s_1 >= s_2 >= ... of sum 1: 1+ε = sum sqrt(s_i) >= sum s_i/sqrt(s_1) = 1/sqrt(s_1). So the largest square alone is at distance 1 - s_1 <= 1 - 1/(1+ε)².
   So at equal excess the rectangle is always strictly further from the squares. For large ε the two gaps to 1 are about 1/(4(1+ε)²) and, for equal squares, 1/(1+ε)².
   Repair: delete the sentence, and reword the question before it, since "which sets take over afterwards" assumes that some do. For example: "The plane. Are rectangles the worst sets for every excess? Families of distant squares are never worse." The second sentence is proved by the lines above.

3. **Proof, Section 5, "By Markov's inequality there are shifts with ...": both properties are needed for the same shift, and this is not shown.** It is true. For fixed δ > 0 the event P(E_η) <= (1+δ)P(E) has probability at least δ/(1+δ), while P(|E_η Δ E| > s) tends to 0 as η tends to 0 for every fixed s. So for small η both hold with positive probability; then let δ and s tend to 0 slowly.
   Repair: add this sentence. Also say that E_η is almost surely a finite union of cells, because the mean number of cells is |E|/η^d.

4. **Proof, Section 5, first line: P(E) = sum_i P_i(E) is used as a definition, but the claim page defines the perimeter by the l^1 norm of the normal.** The two agree by the standard slicing theorem for sets of finite perimeter.
   Repair: name that theorem (for example in Ambrosio, Fusco and Pallara, Functions of Bounded Variation and Free Discontinuity Problems, Section 3.11; I give this place from memory, please check it).

5. **Claim page, "Open", first item (small).** Conjecture 20 as printed is about all covers G, with the factor ρ(G). The Loomis-Whitney inequality, with ρ = d-1, is a special case. Repair: "Their Conjecture 20, in the Loomis-Whitney case: ...".

6. **Proof, end of Section 2 (cosmetic).** For x = 0 the strict sign in "< 3.4x" fails. Repair: write <=. Nothing depends on it.

Optional: Theorem 2 refutes Conjecture 21 for even d. Theorem 3 does it for odd d too, whenever 2(d-1) > c'², and gives the lower bound of order d for odd d. One clause on the claim page would cover "the right factor is of order d" for all d.

## What was checked

**Sections 0 and 1.** (1), both cases of (F1), and (F2). The chain-rule form D = sum_i I(X_i ; later | earlier) and I_i <= D. The identity D = sum s_i - sum w_i, where sum ln p_i = (d-1) ln N + sum s_i. The divergence bound (d-1)D <= d²ε; Pinsker with TV equal to half the l^1 distance gives x/sqrt 2. The identity v_i = I_i + w_i, and sum v_i <= dD + sum w_i <= d(D + sum w_i) <= d²ε. All correct.

**Section 2.** Recomputed:
- φ(s) >= s²/3 on [-1,0]; φ(-1) = 0.3679 > 1/3; exp(-sqrt(3/128)) = 0.858; 1/(64*0.85) = 0.0184.
- 1/ln(4/3) = 3.476, and 3.48/64 = 0.0544 < 0.06.
- The variation argument: the rise from 0, the dip at t0 and the fall to 0 give 3p - 2y <= 2p + e, so y >= 0.49p. The number of edges between two neighbouring layers is at least the difference of their sizes.
- 1/0.49 = 2.041 <= 2.05. For (6), -ln(1-3.48v) <= 3.48v/0.9456 = 3.68v <= 3.8v. Both cases of (7).
- The median step: the ratio |R∩C|/max(|R|,|C|) is bounded correctly, c is an integer, and the nested placement of C is possible.
- Final sum: 0.7071 + 1.7321 = 2.4392, and 7.3/8 = 0.9125, together 3.352 < 3.4. For x < 1/8 this is below 0.425 < 1/2, so (F1) applies and gives 6.8x.
So 8 is reached for all x. Just below 1/8 the proof gives 6.8; the number 8 is needed only for x >= 1/8, where one point is a cube with |S Δ C| = |S| - 1. Small sets make no trouble: no step needs a = N^(1/d) to be an integer or large. Two neighbouring points in high dimension have ε about 0.193/d, so x is about sqrt(0.193 d) > 1/8 and they fall in the trivial case.

**Section 3.** The excess (u-1)²/(2u) <= φ²/8 is right. The three cases cover every side length c. They cover every position too, because they use only |S∩C| <= |C|, |S∩C| <= |S| and |S∩C| <= a^h c^h. The last chain gives d/sqrt 2. Conjecture 21 as printed says |S Δ C| <= c' sqrt(dε)|S| for some cube C, with c' absolute. The boxes have ε > 0 and contradict it for every even d > 2c'², with ε as small as one likes.

**Section 4.** Corollary 3 is quoted correctly (B is a product of arbitrary finite sets) and is used with 2ε in place of ε; exp(-dε/(d-1)) >= 1 - 2ε holds for d >= 2. The passage from the sets B_i to the intervals J_i through the marginals is valid and uses only (4) and (7), which do not depend on Pinsker's inequality. So the loss (3) really disappears. The expansion of |R Δ C|, the bound sqrt(2h) (sum t_i²)^(1/2) and the error O(ε) are right. c_d = sqrt(4d floor(d/2)) is sqrt(2) d for even d and sqrt(2d(d-1)) for odd d. The excess of S_m is exactly h/(d m(m+1)). The three ranges of ρ give at least 2ht - O(t²), and 2h sqrt(d/h) = sqrt(4dh) = c_d.

**Section 5.** Correct with items 3 and 4 filled in. The compactness step, the trivial case and the factor 16 are right. The deficit bound A(E)²/(256 d²) follows with the usual definitions, because the support function of the cube [-1,1]^d is the l^1 norm.

**Claim page, other sentences.** Theorem 8, Conjectures 20 and 21 and the remark on [a]^(d-1) x [b] match the printed text, apart from item 5. c_2 = sqrt 8 is right.

**Not checked, because the sources were not given to me:** what the page says about Harutyunyan, Kloeckner, Mainini and Schmidt, and Figalli, Maggi and Pratelli (in particular the exponents 6 and 5, Conjecture 1.4 and the sharp planar constant), and the report on the literature search. The numbers in Theorem 2 are consistent with the lower bound of order n² that the page attributes to Harutyunyan.


Author's note: all repairs listed above were made before landing. The open question on the plane was corrected (it is about squares of the same area as the set) instead of deleted. The passage on Barber, Erde, Keevash and Roberts was added after the review.

## Second reading, after the repairs (by the reviewer)

Items 1 to 6 are settled. Checked by hand:
- Item 1 and the odd d: c_d > c' sqrt(d) means 2d > c'² for even d and 2(d-1) > c'² for odd d, so d > 1 + c'²/2 is enough in both cases. As the quotient for S_m tends to c_d, the sets S_m with large m contradict Conjecture 21. The factor sqrt(d) between the two kinds of box is right for small excess.
- Item 2: the new text is about squares of the same area as the set. My objection was about squares of any size, the distance used in Theorems 1 to 3, and does not apply to it. Four distant squares of area 1/4: 1+ε = 2, and a square of area 1 meets them in at most 1/4, so the distance is at least 2 - 2/4 = 3/2, and this is attained. Rectangle 4 x 1/4: 1+ε = 17/8, largest overlap 1/4, the same distance. At excess 1 the rectangle has distance 2 - 2/(2+sqrt 3) = 1.46 < 3/2, so the four squares are indeed worse there.
- Items 3 and 4: both Markov bounds are right, and for small η one shift has both properties; the slicing theorem is named.
- Items 5 and 6: done.

Wording only, not needed for the verdict: "distance 3/2 from every square" should be "distance at least 3/2 from every square", since a square far away has distance 2.

Not checked by me: the passage on Barber, Erde, Keevash and Roberts, and the other attributions listed under "Not checked" above.

Added on 2026-12-16 by the prover: Section 6 was read line by line by a second AI agent (pal-lead), who found no error. That agent is not a fresh reader, because the first sketch of this section was theirs.
