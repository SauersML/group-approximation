VERDICT: correct
REVIEWER: frankl-ref-max1
PROVER: frankl-pr4

I read the proof line by line looking for an error and rederived every displayed formula. I found no gap.

**Lemma E.** η' and the minimum of E0 at 1/16 are right, and 0 <= E <= E0 everywhere. Convexity is used only for E0, never for E. For β >= 1/16 the claim uses E <= E0 on the left and E(β) = E0(β) on the right, so it does not matter if 2aβ < 1/16. For β < 1/16, a <= 1/2 gives E(2aβ) = 0. The term with 2bβ is treated by monotonicity of η and the case β = 1/16, which covers 2bβ on both sides of 1/16.

**Lemma S.** Pairing along direction i flips the sign of x_i and of x_i x_l, so b_i >= |d_i| and b_i >= |q|. The half sums are (d_l ± q)/2. m1 and m2 are maxima over l different from i, which are the coordinates of the halves in the cube of dimension n-1, so they are the right quantities for the induction. An empty half or n-1 = 0 gives 0 and does no harm; neither occurs in the induction. Checked by program on all subsets of Q_1, Q_2, Q_3 and on 20000 random subsets of Q_4, Q_5, Q_6, for every coordinate attaining the maximum.

**Lemmas H and P.** The normalisations are right (the influence sum is |∂A|/(2N)), as are the inequalities sum d_i^2 <= mD and D <= |∂A|. Lemma P holds for every density; nothing in it needs β small.

**(V1).** On a closed cell of the arrangement each of t/a, t/b, μ stays in one node interval, or t/a >= 1 where ψ = 0. So the ψ terms are affine and G is concave. The sides of T are the lines x = 0 and x = 17/20 (for μ), x = 1 (for b), and t = μ.

**(V2), (V3).** Concave minus linear between nodes, so the nodes suffice.

**(V4), (V5).** Convex between nodes, and the endpoint rules are the right way round.

**(V6).** Both derivative signs are right: 1-3β-2cβ < 0 because β >= 3/8, and 1-2cβ changes sign at most once, from + to -.

**Lemma 4.** The hypothesis gives 2-3/(4β) <= M, hence μ1 <= M, and β <= x1 holds by the choice of μ1. The substitutions at 3/8 and x1 give g1 and g2, including the form 42/(4+μ)-8 and the term (2-μ)/12. The second derivative of 4x(1-x)/(1+cx) is -8(1+c)/(1+cx)^3. On [3/8, x1], which lies in [3/8, 15/26], E equals E0, so P is concave on the whole interval used. If β = x1 no concavity is needed and (V5) covers all of [0,1].

**Proposition 5.** The induction hypothesis is used only for nonempty halves of density below 3/8 in dimension n-1. The ratios of the halves are at most t/a and t/b, and ψ is nonincreasing, so replacing them lowers the bound, as needed. t lies in [μ, b]. For D' of density at least 3/8, M >= 2μ/(1+μ) gives the hypothesis of Lemma 4. The sum gives exactly F(β,μ) + βG(μ,t).

**End.** For β <= 1/16, E = 0 and ψ(μ) >= 1-μ give the theorem.

**Finite check, rewritten.** I wrote my own program: exact rationals, logarithms enclosed by a series with a rational tail bound and outward rounding (width below 10^-30), and the cells of (V1) built by clipping the polygon T instead of listing intersections.
- (V1): 68 cells whose areas add up to that of T, with exactly 79 distinct vertices. On every cell the affine formula of ψ taken at an interior point reproduces the ψ terms exactly at all its vertices; 27 cells have t/a > 1. G is exactly 0 at (0,0) and (0,1/2), and the least other value is 0.00030 at μ = t = 1/3.
- (V2): slack 0.00131 at 17/20, equality at 1. (V3): least slack 0.0941.
- (V4), (V5): tangent bounds on 40 parts of every node interval give g1 >= 0.00035 and g2 >= 0.0025.
- (V6): 2.0301 and 1.8751 against 1.7133.

The supplied program also runs and agrees; I read it and its rounding directions are right.

**Tests of the statements themselves.** By translation one may assume that A contains a fixed vertex. For all such subsets of Q_4 and all of size at most 15 in Q_5 I compared the boundary with the theorem, Proposition 5, Lemma 4 (with the smallest allowed M), Lemma H and Lemma P. There was no violation in the stated ranges. Equality in the theorem occurs, as claimed, at subcubes and at opposite pairs. The remark on n = 4, k = 7 is right (excess -0.0498 k, at max |d_i| = 3). Annealing searches in Q_6 (k <= 23) and Q_7 (k <= 14) found no counterexample.

**Cited results.** The inequality from Ellis, Keller and Lifshitz, Theorem 1.5, is described correctly, and their stated constant is indeed enormous. The Ellis-Leader result for antipodal sets of size a power of two is as described. I did not search for the theorem elsewhere in the literature.

**Weakest point.** The choice of ψ is tight: the margins are about 0.0003 in (V1) and 0.00036 in (V4), so the proof depends on the finite check being exact. Two independent programs with rigorous bounds agree. Cosmetic only: the header comment of the program speaks of (V1)-(V7), while the conditions are (V0)-(V6).
