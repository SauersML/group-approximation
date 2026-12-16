VERDICT: correct
REVIEWER: frankl-ref-three
PROVER: aop-frankl

Source. I opened arXiv 1609.04270v3 and read it. Theorem 2 there: for A in P([n]) antipodal (closed under complement), |∂A| >= |∂(I ∪ I')|, with I the initial segment of the binary ordering of size |A|/2 and I' its antipode. No condition on |A| (the abstract also says "of any size"); the reduction to |A| <= 2^(n-1) is made only inside the proof, by complements. Identification with {-1,1}^n and x -> -x is made in the paper. This is what the route quotes. Journal data (European J. Combin. 70 (2018) 149-154) agree with the DOI record.

Translation, redone by hand.
- Direction of bit j: blocks of 2^(n-j) consecutive vertices, only the block with r filled vertices contributes, min(r, 2^(n-j)-r) edges, which is 2^(n-j) dist(2^j t, Z). Summed and multiplied by 2/2^n this is F(t); terms with j >= n vanish.
- For k <= 2^(n-1) the segment has at most 2^(n-2) vertices, so it lies in 00 and its antipode in 11. These differ in two bits, so no common vertex and no joining edge. The antipodal map is an automorphism, so the total is 2F(x/2).
- F(y) = 2 dist(y,Z) + F(2y)/2 at y = x/2 <= 1/4 gives 2F(x/2) = 2x + F(x). Times 2^(n-1): k + b(k).
- Boundary cases: n = 0 and n = 1 allow only the empty set under |A| <= 2^(n-1), and the bound is 0 = 0. For n >= 1 antipodal sets have even size, so |A|/2 is an integer.

Computation (exact integers and fractions). n <= 4: b(k) as the minimum over all subsets, equal to the initial segment and to 2^(n-1)F(k/2^n) for every k. All antipodal sets for n <= 4: the minimum for each size equals |∂(I ∪ I')|, also above half size, and equals k + b(k) = 2^(n-1) g(k/2^n) for k <= 2^(n-1). Same check on all 65536 antipodal sets for n = 5. No deviation. Above half size k + b(k) is too large (n = 4, k = 10: minimum 16, formula 20), so the restriction x <= 1/2 in the claim is needed.

Weakest point. The inequality itself rests on the cited paper; I read its statement and the reduction of Theorem 2 to its Theorem 3, but did not referee its induction. The words "first two bits" silently assume n >= 2, harmless as said above.
