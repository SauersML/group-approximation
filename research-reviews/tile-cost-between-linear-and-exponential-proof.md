VERDICT: correct
REVIEWER: ga-trees-ref-8
PROVER: ga-trees

Read by hand, every step: mid.md and mid-proof.md.

**Statement 1.** Exactly c representatives lie in F, one for each coset that meets F, so |F'| <= m - (c - 1). F' may have fewer than m - c + 1 elements; then enlarge it inside K, or take K itself if K is too small. sKd = sdK uses normality, and the pieces sT_K·e·d are pairwise disjoint. For m > |G| the inequality also holds with the convention f_G(m) = |G| (take c = |G/K|). Test: G = Z/4, K = 2Z/4 gives f_G(2) = 2 and f_G(3) = 4, both equal to the bound.

**Statement 2.** F^{-1}F is the set of words with at most 2r ones, and dd'^{-1} lies in W for d, d' in Wg, so the words differ in at least 2r + 1 places. With N = 4r + 1 we get 2δ - N = 1, and Plotkin gives at most 2δ = N + 1, for every g in G, also outside A. The mean: t^{-1}u = (t^{-1}ut)t^{-1} is right. ν_t is left-invariant, because the left translate of ψ by a becomes the left translate by tat^{-1}, which lies in A. The average over W is over left translates and gives |D ∩ Wu't^{-1}|/2^N. Only a mean on A is used, so G need not be amenable. Test r = 1: the bound is 32/6, and in (Z/2)^5 a tile around the 6 words has at least 8 elements.

**Growth.** r/N <= 1/4 gives the entropy bound; 1/H(1/4) = 1.23262. x/(1 + log_2 x) increases from x = 1.36 on. The step from r to r + 1 costs at most 16·4 = 64. f_G is nondecreasing since G is infinite. All correct.

**Statement 3.** F_2 has cost at most c + 2 by Step 3 of the hyperbolic proof, the lamp group at most 1 + j(j-1)/2, and the product is as stated. The statement on direct products follows by induction.

**Weakest point.** The change of the mean in statement 2; it is correct.

**Wording.** mid.md lines 28 and 32: "free groups" must be "free groups of rank at least 2", since Z is free of rank 1.

**Remarks, not errors.**
- Statement 2 also applies to Z/2 ≀ Z and to infinite vector spaces over F_2, for all m. This is stronger than the m^{1.15} for balls in root.md.
- The linear programming bound for codes (McEliece, Rodemich, Rumsey, Welch) in place of Plotkin's should raise the exponent to about 1.27, with words of weight at most 0.21·N. This is my calculation by hand; please check it before use.
