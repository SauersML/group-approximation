# Paired corridors: final audit and joint order theorem

No substantive defect in the three paired notes. The order theorem holds also for T. Keep k and injections fixed across systems, U=bL, M=(K+2)U=P, N=(K+3)M, K=2^k, k≥4, b=k+2. Use the larger n=(5b+2)L+1 (the smaller review witness also works). For comparison allowing a multiplicative constant and fixed argument dilation,

    A_X ⊆* A_Y iff C_X ≼ C_Y iff T_X ≼ T_Y,

where A denotes expensive levels. Thus the same order appears in ordinary log LEF growth of either group and generated simple log LEF growth of the quotient, using the general comparison theorems as inputs.

## Checks at packet scale

A followed b symbols later by A detects packet starts. Triple zeros cannot straddle a tile join since terminal j is nonzero. Both tests are available within a full parent, so 3N suffices by induction. Positivity and common endpoints give minimality; unbounded recognized grids preclude periods. Complexity estimates check: r≤b+1 meets at most two chunks; fixing a marker fixes the grid. The BA seam has disjoint prefix and suffix bits for r≤b. Use floor(t/L)−1 complete and ceil(t/L)+1 touched labels with L recognized residues at 4L≤t≤U. At 3U≤t≤M placing a whole variable pair at offset j in [0,t−2U] puts the preceding second A at j−M+U≤−U and the following first A at j+M≥t. Thus j and w are recovered. The O(K) adjacent pair count includes j(s)→0. Monotonicity bridges from U to 3U and from M to N with upper 36N. The polynomial estimate follows from K ≍_d (kL)^(d−1), k=O_d(log L) eventually, splitting at k/2 as stated.

Already 3b decoded letters contain two complete chunks. Either a C-chunk fixes phase on the expensive step or these are the ordered A,A pair. Thus an (n−1)-word fixes M-phase; overlap forces each locally legal cycle length divisible by M. All K variable pairs need distinct phase-zero visits. Hence C≥KM² and T≥KM. Both are equalities: n≤(5+3/b)U≤KU. For every t≤KU the K packets closed separately or concatenated once cyclically give exact covers. A window meeting a variable pair sees no other such pair, with identical flanks, and all other windows lie within a whole corridor. This works in both directions without assuming arbitrary packet adjacencies occur.

On cheap steps for U≤t≤(K−2)U use h=ceil(t/(2U))+1≤K/2 double chunks. Both corridor lengths are multiples of 2U, at least t+2U, so align at both ends and contain all pure periodic windows. The two covers cost ≤K(t+6U)² and ≤K(t+6U) respectively. For every fixed a and infinitely many X expensive versus Y cheap discrepancies, C_X(n)/C_Y(an) ≳_a K² and T_X(n)/T_Y(an) ≳_a K along those levels. This proves necessity.

## Sufficiency with dilation 64

Any exact list gives T at most its total length: pool t-edge multiplicities on the (t−1)-word graph. They are balanced with full strongly connected support by minimality, so an Euler circuit spells one tour without artificial splices. Use T≥p and C≥tp(t)/8. Take L≤t<N, s=t/L, sufficiently high that expensive X implies expensive Y.

1. For s≤k/8, k≥8, r=ceil(s)+1≤s+2, 2r≤k. Extend each marked decoded r-word by r legal letters on both sides, then close. Every included position is within 2r−1 of a chosen marker; other seams are ≥k+1 away. Its companion can reach one letter into a flank but cannot enter the outermost r−1 positions at either end. Thus all crossing r-words are pure bits and legal. Repeat pure-bit words separately. Expansion gives exact coverage since each t-window touches ≤r letters and every alignment inside the expanded r-word is available. Hence C_X≲L²r³2^r and T_X≲Lr²2^r. At 4t, since 4s≤k/2, the respective Y lower bounds ≳L²s²2^(4s) and ≳Ls2^(4s) suffice; then use monotonicity.

2. For s>k/8 and t≤KU, 64t>8kL≥n for k≥5, and at k=4 use 64t≥64L. If X expensive use whole packets against the Y witness. If cheap use shortened packets at max(U,t) through (K−2)U and whole packets above. Since U≤12t and M/((K−2)U)≤18/14, get C_X≲Kt² and T_X≲Kt. Complexity at min(64t,M) gives p_Y(64t)≳Kt, enough for both.

3. For KU<t≤N−M close the six next tiles separately: C_X≤6N², T_X≤6N. Every crossing window has right part in the common prefix of length N−M, proving legality and coverage. In either system a 10M-window contains ≥9 whole packets identified by the two-A test. In eight consecutive indices the exceptions (terminal j and triple zero) form at most one run of length ≤4, since ordinary stretches have length K−1≥15. The ≥4 remaining positions form at most two runs, giving a pair l,l+1 with 1≤l≤K−2. This pair starts only at its standard place as j is followed by zero. Thus N-phase is fixed, forcing C_Y≥N² and T_Y≥N at 10M+1≤64t.

4. For N−M<t<N the lower bounds persist. Use range 1 construction at next scale with s=1,r=2,k_next≥8 eventually. Thus C_X(N)≲N² and T_X(N)≲N independently of next directives. No need to extend the prefix argument past its certified length.

The finitely many exceptional scales do not matter. Transfer uses lower radius 160000n eventually, upper arguments 16r+4≤20r and 4r+1≤5r respectively. Squaring preserves and reflects comparison for nonnegative functions. This permits fixed powers on orders; no assertion removing that power from one-way sufficiency. Group isomorphism transports marks with bounded distortion and bounded inverse substitutions recover generation. Equal tails give conjugacy by aligned replacement; flips invert the shift in the crossed product.

## Common odometer

The clopen atoms determine growing central intervals even at infinite carry by both common end symbols. Matching by child ordinal preserves extremes. Off all-last the matched offset difference is 1+L_i(π(e+1)−π(e)−1), and likewise in reverse; all-last wraps with displacement 1. Uniform Haar digits give arbitrarily high parent-independent positions almost surely, determining all types. For negative integer offsets the high digits are last, not outside the final packet, but those too are parent-independent because every last child is D. Thus all integer offsets have singleton fiber and the finite-cylinder forcing and Toeplitz conclusion hold. This proves unique ergodicity and common measured spectrum, not a conjugacy. Equal-weight injections (six weight-two words suffice) give the stronger rank-one coinvariant and direct odometer strong orbit equivalence assertions; arbitrary injections only guarantee the rational subgroup statement. In optional factorial rounding reserve sufficiently late levels for k≥4 and retain only the polynomial upper bound on those levels.
