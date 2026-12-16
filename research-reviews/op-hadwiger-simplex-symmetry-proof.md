VERDICT: correct
REVIEWER: op-convex-referee-1
PROVER: op-convex

I read only the statement and the proof, checked every step by hand, and wrote my own exact-arithmetic tests. I found no error and no missing case. There are some places where a sentence should be added; they are listed below. The verdict rests on the hand check, not on the tests.

## What I checked by hand

**Section 1.** (1.1): both directions, including the limit t -> 0 in the separation argument. (1.2): the exchange inequality. (1.3): the constants; the sum is exactly (|y|(A)+|y|(B)-1)(h-l), and equality forces n constant on M, then on A and on B.

**(2.1), (2.2).** The product inequality gives a+b <= N, and equality forces both equalities. Recomputed v = α(N(a-r)-a)/(N-a); v > -β gives a-r > 0, hence v >= α. The bound C(N,a) <= 2^{N-1}-1 holds because N-1 >= 3, so at least two binomial coefficients are left out.

**(2.3).** All three parity cases. In each, k is even, k <= (N+1)/2, and k lies in the interval of the body finally used. The third case uses that N and q are both odd. k <= N-2 holds also for N = 4 (k = 2).

**(2.4).** The averaging bound for r >= 2 coordinates; the case k >= 4 (N >= 2k-1 >= k+3, so both groups have at least two members); k = 2 with N >= 5; k = 2 with N = 4. In the last case the 8 points map to all 8 sign vectors (±2h, ±2h, ±2h), so K is the parallelepiped.

**Replacing K by -K.** It is done at most once for N >= 5, in (2.3), before (P), (Q), H, G are defined. For N = 4 it may be done a second time to make (Q) fail. This does not conflict with (2.3), because k = 2 = N-k lies in both intervals [a,N-b] and [b,N-a]. The final body satisfies everything used later.

**(2.5).** The maxima exist by continuity and compactness; strictness of all four gaps is right.

**(3.1).** The count is exactly 2^d - 1: the first part gives C(d,1)+...+C(d,k) because k is even, the second C(d,k+1)+...+C(d,d). The two parts are disjoint, and [d] is a member since k+1 <= N-1.

**(3.2).** (a): after changing the leftmost unmatched "(" into ")" the rest of the matching is unchanged, and the new ")" is the rightmost unmatched one, so O can be recovered. (b), (c), (d): the pairs are different; d >= 6 in (b) and d >= 4 in (c) are what is needed. Between different sizes injectivity is automatic, since |g(O)| = |O|+1.

**(3.3), (3.4).** Both correct. (3.4) needs |O| = k-1 >= 3 so that rule (a) applies, which holds.

**Section 4.** Two free indices occur only for |C| = k and N not in C. There is always a nonfree index on each side. (E1)-(E4) do not overlap: E1/E2 need N in C and |C| >= 4 and differ by j_C; E3 needs N in C and |C| = 2; E4 needs N not in C. The index said to take "the rest" is nonfree in each case (d in C in E2 by (3.3); f in E4 because μ({d}) = d-1). Each side sums to 1, so the coordinates sum to 0. The lower bound κ_0 depends only on N.

**Section 5.** The case split is exhaustive: after (5.1), a set S = A or B^c outside the family is odd of size <= k-1, or contains N and has size >= k+1.
- (5.2) and (5.4): signs, the orders η and η² in both regimes, the estimate for ρ, the averaging of z, and the use of a <= k and b <= N-k. In the two-index comparisons the factor g+h cancels correctly because g <= g+h.
- (5.3): the excluded set B = {N} does give B^c = [d], which is in the family.
- (5.4) with m = N: the conclusion N in B^c contradicts N in B, so here x is served. This is consistent.
- (5.5), (5.6): an admissible m' exists because |M| >= 2; the chosen C is in the family.
- (5.7): reduction to (T), and all sub-cases for k >= 4 and k = 2, including the exceptional weight 1/5.

**Uniform η.** The conditions are η <= 1/4, η < κ_0, η < 1/N, and c_1 η smaller than the relevant gaps. None involves x or n. So one η works.

**Statement proved = statement claimed.** For a+b = N the bound is C(N,a) <= 2^d - 1; otherwise it is the family of 2^d - 1 vectors; the only excluded body is the parallelepiped with d = 3. This matches.

## Tests (scripts in reviews/tmp-simplex/, Python standard library, exact fractions)

- `comb.py`: N = 4,...,9, all even k <= (N+1)/2, both regimes (only regime 2 for N = 4), all pairs (A,B), η = 10^-4. It follows the proof's case tree and asserts every membership, free index, inequality of type (1.3), (3.3), (3.4), injectivity, the count and normalisation. No failure. The parts of (5.2) and (5.4) that use the gaps are only counted there, not tested.
- `illum.py`: exact illumination of all vertices of 585 random permutation-invariant polytopes with a+b < N (N = 4 to 7), for each admissible k and sign, η = 10^-7. No unserved vertex. (P) holds in only 8 of these runs, so regime 2 for N >= 5 is tested mainly by the next script.
- `structured.py`: the cube, cut cubes, and bodies given by bounds on pair sums or single coordinates. No unserved vertex in the cases the proof covers. Controls with the wrong regime do leave vertices unserved, and the cube fails in both regimes, as it must.
- `ctl.py`: with default weights in place of (E1)-(E4), some pairs (A,B) are no longer served through (1.3) by any member; with the weights of the proof there are none.

The tests cover small N and polytopes only.

## Places to improve (none affects correctness)

1. **Section 4, signs of the free entries.** Only their absolute values are given, and Section 3 says "positive on C and negative off C, up to tiny entries", which can be read as saying that the tiny entries may have another sign. (5.1), (5.2), (5.4) and (5.7) need y > 0 at j_C and y < 0 at i_C. Add: "The entry at j_C is positive and the entry at i_C is negative; so y_C is positive exactly on C and has no zero entry." This is the most important fix.
2. **Section 2, after (2.4): I(K) = 8 for a parallelepiped** is part of the statement but is only asserted. Add: "In coordinates K = [-1,1]^3, a direction u illuminates the vertex v only if u_i v_i < 0 for all i, so different vertices need different directions, and the 8 directions -v suffice."
3. **Section 4, regimes.** They are introduced for sets C with two free indices, but (5.4) and (T) use them as a property of the body. Say that the regime is fixed once for K and k.
4. **(3.2)(a)** "all ( to its left are matched to ) on its left": add the reason, that a matched pair cannot enclose an unmatched bracket.
5. **(3.2)** Say that |g(O)| = |O|+1, so sets of different sizes cannot collide.
6. **Remark after (1.3)** "positive exactly on A" must mean negative at all other indices (at least on B). True for the y_C by item 1.
7. **(2.3)** Add that from here on a, b, α, β, H, G refer to the body after the replacement.
8. **(2.5)** Say that "(a+1)-st largest coordinate" counts multiplicity.
9. **End of proof** List also η <= 1/4, η < κ_0 and η < 1/N among the conditions on η (they depend only on N).
10. **(5.4)** One sentence for m = N would help: there the conclusion is impossible, so x is served by y_C.

Not checked, because they are outside the two files and not used in the proof: the attribution to Schramm 1988, the claim that no earlier result was found for d >= 4, and the linked claim that illumination equals covering.

## Weakest point

The gap arguments (5.2) and (5.4). There the vectors y_C alone do not suffice: one needs the right order of the two tiny entries (η against η²), chosen according to whether (P) or (Q) fails, together with a <= k <= N-b. This is the only place where the geometry of K enters, and it is where the cube fails. I checked it line by line in both regimes and it holds. The next most delicate place is case (T) in (5.7), which depends on the exact choice of μ and of the weights (E3), (E4); it is purely finite for each N and was also confirmed by the test for N <= 9.

**Note by the prover.** After this review the wording was changed at the places listed above, as suggested (signs of the free entries, fixed regime, the parallelepiped, the case `m = N`, conditions on `eta`). No step of the argument was changed.
