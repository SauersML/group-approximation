# Independent audit: squared covers and LEF consequences

**Pass.** I found no substantive error in `cycle-cost.md`. The group consequences below assume `cycle-equivalence.md`, not an independent check of the fixed Steinberg transfer.

## Counting and circulation checks

Use a directed multigraph, including loops for n=1. Overlap around a closed walk identifies its edges with the windows of the repeated first letters even for walks shorter than n. Splitting preserves coverage; private edges ensure linear independence. The circulation minimum exists by taking a compact feasible cost sublevel. Count loops twice in fractional degree: loops and parallel pairs are permitted undirected cycles. No lone fractional incidence can balance an integer. Perturb along an undirected fractional cycle by signed orientation, choosing nonincreasing cost and stopping at the **first** integer hit (floors are at least 1). Fractional support strictly decreases. Decomposing gives squared cost at most vT, not necessarily optimal. Reusing one extending word at different offsets is valid because the walk counts occurrences. The first-break and length-floor arguments work: floor(n/2) is at least the sum of any two integer periods strictly below n/4. In the de Bruijn example repeating each variable choice separately gives equality K D².

The tile list has K+3 packets. The nonzero final index prevents zero triples across joins. Compatible hierarchies exist by compactness of labels and shifts after finite expansion. The common expanded prefixes and suffixes imply all boundary factors of length ≤L_i occur at every join of level i+1, while every interior factor occurs in every level i+2 tile. With M=(K+3)H, a 3ML window contains ≥3M−1 complete decoded letters and hence a whole next tile. The A marks and zero triple force its start. One complete b-chunk already certifies packet phase by A or the unique C u D index. On a locally legal cycle adjacent windows of length n_i−1 have a common witness in X by n_i-legality. This forces phase advance without presuming any global tiling of that cycle. One extension of each packet type forces K phase-zero slots, and length m divisible by HL contributes m² ≥ (HL)² m/(HL).

Write P=HL and B=bL. For t≤P the touching offsets number at most min(P,t+B−1) by circular counting. Their adjacent pairs are (0,0), consecutive increasing pairs, (K−1,j(s)), and (j(s),0): O(K), not K². Other offsets each give one word. For P≤t<L_(i+1), 36 L_(i+1) ≤ 36(K+3)t. For t<cbL, L times 6^(t/L+2) works even at joins; the exponent of L in 6^(cb) is (d−1)c log₂ 6 + o(1) < d−1. The rounding gives K comparable to (kL)^(d−1) for fixed d.

## Exact strengthening

Throughout n_i ≤ t ≤ P−B+1 one has

    C(t)=K P²,
    P+(K−1)(t−B+1) ≤ p(t) ≤ P+(K−1) min(P,t+B−1).

The lower cost follows by monotonicity. For the reverse repeat each of the K expanded packets separately. A window cannot touch two variable chunks: even the last symbol of one and first of the next require length P−B+2. The surrounding fixed context on either side of any one chunk is identical in all concatenations, and each type occurs in X. Thus the union is exactly legal. Phases are distinguishable by recognition, and t−B+1 phases see a complete variable chunk with all K choices. At any touching phase at most K choices occur. Hence p(t) is comparable to Kt on this interval, which eventually contains every fixed dilation of n_i.

## Group consequences

For F(r)=log LEF(r) in any fixed base, either group, fixed q, N=16r+4, the comparisons imply F(r) ≲ p(N)² p(2N)/N ≲ p(40r)³/r and eventually F(r) ≳ r p(floor(r/160000)). Thus polynomial complexity O(t^d) gives F(r)=O(r^(3d−1)). For r_i=160000 n_i both n_i and 16r_i+4 eventually lie on the same exact plateau, whence

    K P² ≤ log₂ LEF(r_i) < 9 (log₂ q) K P²,
    F(r_i) ≍ C(r_i) ≍ p(a r_i)³/r_i

for every fixed positive integer a. In the polynomial example F(r_i) ≍ r_i^(3d−1), p(a r_i) ≍ r_i^d. In the fast example F(r_i)/p(a r_i)^(3−ε) diverges since K^ε n_i^(ε−1) does. These use a fixed X, unlike the varying de Bruijn family where the group threshold need not be uniform.

Conversely p(c L_i)=O_c(L_i) for fixed positive integers c by the six tile labels and grid. Thus F(L_i) and C(L_i) are comparable to L_i². The polynomial example has limiting lower and upper exponents of F exactly 2 and 3d−1, those of p exactly 1 and d. In the fast example the upper exponents are infinite but entropy is zero by the linear subsequence and subadditivity of log p. Do not state two-sided global polynomial equivalence for d>1.

## Optional constants

Given the asserted injective roots over the finite level ring, even 3 C(n) ≤ log_q LEF(160000 n) holds. Central unital k embeds into each simple quotient, contributing at least d_i² to log_q ring size. The upper unitriangular subgroup has at least the cube of the ring size: a product x12(a)x23(b)x13(c) equal to 1 has a=b=0 by commuting with x23(1) and x12(1), then c=0 by root injectivity. Reordering gives uniqueness for two products.

Good-4h pruning is correct. Good-2h pruning already gives log_q LEF(r)<9 C(8r+2) for h=4r+1: lengths ≥h/2 exceed 2r, enough to separate degrees in [−r,r] for injectivity on the ball. Multiplication only needs the evaluation formula on the larger box [−2r,2r] and h-window legality, not injectivity on that box. Keep the common scalar quotient.
