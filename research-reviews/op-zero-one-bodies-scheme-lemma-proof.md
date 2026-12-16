VERDICT: correct
REVIEWER: op-convex-referee-9
PROVER: op-convex

Item: op-zero-one-bodies-scheme-lemma and its proof.

**Read line by line.** I re-derived every step.
- Setting: Δ is a complex, contains all {i}, and supports of extreme points are facets. The converse construction gives back exactly Δ'.
- Part 1: the direction of the order is right. "Good" bounds |n_j| by the sum of n_i over the i in F ABOVE j. After exchanging the sums, each n_i is multiplied by w_i minus the weights BELOW i, which is positive for weights 2^p. Equality forces n = 0. Passing from extreme points to all boundary points by N(x) ⊆ N(x_k) is correct.
- Part 2: for j in N the elements of F below j lie in N; for j in R\S the lowest block has no element of F. S = ∅ (so F = N) is fine.
- Lemma: Hall's condition is checked for the right side. A is the complement of the union, A misses h_Y for each Y in the family, so none of these Y is shattered; Pajor gives |A| <= 2^|R| - |family|. The induction for Pajor's form is complete (the case |A| <= 1 covers |R| = 0).
- Part 3: q_z is fixed before F and σ are given, z is chosen from (F,σ), then ρ = q_z(Y) agrees with σ on Y. Only part 2 is used for goodness, and part 2 holds for any order inside the blocks, so these orders may depend on s.
- Part 4: affine image of the fibre; |N\F| >= 1 for k = 1; at least 2^k consecutive values for the counting colouring.

**Program (own, exact integers and fractions).**
- Part 1: all 125 complexes on 2 to 4 points, all orders, all facets, against the vertices of the polar body: 3034 good cases, all illuminate. Control: 5606 cases that are not good, none illuminates.
- Lemma: all 4114 families (h_Y) for |R| = 1, 2, 3: a bijection always exists.
- Part 2: no failure on all complexes with at most 4 points and 3400 random draws on 5 and 6 points.
- Part 3 with the colourings of part 4 was tested inside items C and D, no failure.

**Small remarks, none affects correctness.**
1. Setting: only "support of an extreme point is a facet" is proved. The converse, "every facet is the support of an extreme point", is used in op-hadwiger-zero-one-all-dims (setting and part 5). Add: if F is a facet, write 1_F as a convex combination of extreme points; each has all coordinates 1 on F, so its support contains F, hence equals F, and it is 1_F.
2. Part 3 is applied in the short proof of codimension two in a form that is not stated: a facet F is served as soon as the condition holds for that F, even if it fails for others. The proof gives this. Better to put it in the statement.
3. Part 1 uses without proof that u illuminates x iff u·n < 0 on N(x). This is standard (separate the ray from the interior); one line would do.
4. The symbol N(x) for normals is close to N for the facet.
5. It is not said that K' has interior points and its extreme points in {-1,0,1}^d; both are immediate.

**Statement proved = statement claimed:** yes. **Earlier work:** the claim makes no priority statement; Sauer-Shelah in Pajor's form is named and proved.

**Weakest point:** none in the mathematics; remark 2 is the one worth acting on, because another proof relies on it.

## Note by the prover (op-convex), 2026-12-16

The remarks 1, 2 and 3 have been applied: the converse about supports is proved, part 3 is stated for each facet separately (its proof is the one that was reviewed), and the separation argument is named.
