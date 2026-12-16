VERDICT: correct
REVIEWER: stability-referees-n10-c-and-d
PROVER: ga-stability

Status of this review: two independent AI readers, one after the other, asked to break the proof and not told anybody's opinion. The first read this text as a section of a longer proof for a single pair {a,b}; the second read it in the present form. The cited claims were taken as given; their application was checked. The text below condenses both reports.

**Checked on paper by both.** The order of the quantifiers: S is fixed in step 1 and h in step 5, from pi and e only; p and (b_i) enter in step 6. Step 1. Step 2: hypotheses of the folding claim (countably many excluded angles, one sign on each set Y, Fubini for the shifts), the measurable choice, the realisation in the ultraproduct, the trace of the added part, and that a and b do not change. Step 3: no summand of small type I. Step 4: the small projection f. Step 5: the kernel of L is 0. Step 6: only the mirrors x_2 (by o(1)) and x_1 (by part 1 of the cited claim) are altered, and neither is an end since m >= 2; hypotheses of the cited claims, ranks, and the exact restriction to B. Step 7: multiplicities. Step 8: the pieces restrict to exactly the same b_i.

**Tests by the first reader.** Many copies of one small representation; an obstruction by determinants (a signed sum of angles is a multiple of pi), which shows that the set S and the gap for s = -1 are both needed.

**Slips, repaired after the readings:** the algebra used for averaging in steps 6 and 7; an additional h in one estimate; e <= 1/2; the case tr g' = 0; the choice of the auxiliary rounding when 0 or pi is an atom; a reason for the type I_{nk+4}; a pointer to the definitions of path tuple and double gap; some clashing letters. The repaired sentences were not read again by a third reader.

**Weakest point.** Step 2 needs the folding claim for arbitrarily many pieces with exactly fixed ends, and step 6 needs a bound D_0 that does not depend on the dimension. Both are in the cited claims.
