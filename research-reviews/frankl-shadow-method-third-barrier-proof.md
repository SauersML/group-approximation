VERDICT: correct
REVIEWER: frankl-ref-three
PROVER: aop-frankl

Checked by hand.
- Step 1: block count for each bit, total F(t). Correct, terms j >= n vanish.
- Step 2: 2dist(x) + dist(2x) is 4x on [0,1/4] and 1 on [1/4,1/2], so F <= 1 + F(4x)/4 and sup F <= 4/3. Below 1/4: g <= 4y + 2/3 < 5/3. On [1/4,1/3): g(y) - 2 = (g(4y-1) - 2)/4, 0 <= 4y-1 < 1/3, distance to 1/3 multiplied by 4, so finitely many steps end in [0,1/4). Correct.
- Step 3: |S| = beta 2^(n-1) + 1 >= 3, density beta'/2 < 1/6, so S in 00, -S in 11; |A_0| = beta 2^n + 2; influence 2F(beta'/2) = g(beta'); all d_i = 0 by symmetry. Correct.
- Step 4: vertices 0, 1, 2 have coordinate sums (-3,...,-3,-1,-1), so removal adds (3,...,3,1,1); w adds (-1,1,-1,...,-1,1,1). Total d = (2,4,2,...,2), sum 2n+2, sum of b_i = (4n+4)/2^n. Size is beta 2^n + 2 - 3 + 1. At most 4n edges touch the four vertices, each worth 2/2^n. Correct.
- Order of quantifiers: beta is fixed first; the conditions n >= 5, beta 2^(n-1) an integer >= 2, beta + 2/2^n < 1/3 hold for all large n for every dyadic beta in (0,1/3), however small, and g is continuous with g(beta) < 2. So the claim is proved for every large enough n, with a threshold depending on beta.

Computed exactly (I, all d_i, all b_i from the definition, not from the formulas). In every case d = (2,4,2,...,2), the density is exactly beta, and the final bound holds.
- beta = 5/16: smallest allowed n is 7; I + sum b = 2.375, 2.1875, 2.0625 for n = 7, 8, 9, then 1.984375 at n = 10, and below 2 at n = 11..14 (g = 1.875).
- beta = 21/64: smallest allowed n is 9; at least 2 for n = 9..12 (2.001953125 at n = 12), then 1.9873046875 at n = 13 and 1.97900390625 at n = 14 (g = 1.96875).
- beta = 1/8, 3/16, 1/4 from n = 5; 1/16 from n = 6; 1/256 from n = 10; 1/1024 from n = 12, up to n = 14: below 2 from n = 5, 6, 8, 6, 10, 12 on. 85/256 is still above 2 at n = 14 (2.001953125), as expected from g = 1.9921875.
- Step 2 on all points k/4096: no exception.
So "large enough" is really needed: the smallest n allowed in Step 3 does not always give a value below 2, and the text does not say it does.

"Meaning". The derivation is right: with A the family of complements, I + sum b = 4 E/2^n, E the number of edges going up into A, which is the size of the external upper shadow, at most 2^(n-1) by Theorem 1.3 of the paper of Karpas. I opened the three cited papers: each contradicts I + sum b <= 2, for densities below 1/2, by an argument about arbitrary cube subsets of that density (Karpas Section 5, Wan Proposition 1.5, Long Theorem 2). The conclusion drawn is only that an inequality depending on the density alone cannot work below 1/3 in all dimensions. That is what is proved. The sentence that the sets are not complements of union-closed families "in general" is even weaker than the truth: they never are. If vertex 3 is in S, then A contains 3 and its antipode, whose intersection is the removed vertex 0; if not, A contains the antipodes of 1 and 2 but not their intersection, the antipode of 3.

Weakest point. The background in "Meaning" is slightly simplified: at densities of 1/2 and more the cited proofs use the sharper bound 4(1 - beta), not 2. This does not touch the claim, which is about densities below 1/3. The nodes frankl-karpas-external-shadow and frankl-boundary-bias were not read; the first I replaced by the published theorem.
