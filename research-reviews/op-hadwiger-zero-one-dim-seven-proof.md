VERDICT: correct
REVIEWER: op-convex-referee-9
PROVER: op-convex

Item: op-hadwiger-zero-one-dim-seven and its proof. The statements op-hadwiger-zero-one-largest-facet and op-hadwiger-zero-one-codim-two were taken as true, not checked here (a proof of the second is my item D).

**Reduction.** d <= 6 is case 1 of the first; facets with at most 3 elements are case 2; a facet with at least 5 = d-2 elements is codimension two. What is left is d = 7 with largest facets of exactly four elements. Complete. (1) is right and uses |F| <= 4.

**Case 1.** Y = R: |N\F| >= 3 and any three of 100, 010, 001, 111 are a basis. Y = R\{r}: failure of P(N,r) gives i, j with Y ∪ (N\{i,j}) not a face, so N\F != {i,j}; it has at least two elements, so two different nonzero vectors of F_2^2. All nonempty Y are covered.

**Case 2.**
- (4): t(z') = t(z)+λ(i+j); λ != 0 excludes t(z') = i and λ != 1 excludes t(z') = j. Right.
- (5): an element l of F below j that lies in D' would be in D'\D, so above j. Right; D' need not contain D or be contained in it.
- T = R: F = N, S = ∅. |T| = 2: D ∩ N is nonempty, so the parity of z is free, S = {y} = F\N.
- T = {1}: |D| >= 3 gives {1,i,j} ⊆ D, and maximality of F gives equality. z is free on i and j, so (4) applies. D' = {1,t(z),j} is of the form in (2) since t(z) != j, does not contain i, and D'\D = {t(z)} is the top of N. Same for j. For the vertex 1 the set is {1}, because 1 is lowest of all; here this rule is really needed.
- T = {2} (or {3}; rules and hypotheses are symmetric in 2 and 3): two vectors z with the prescribed parity differ in both i and j, so (4) applies together with the parity. The vertex 2 is in the lowest block and 1 is not, so only 3 can be below it: a subset of {2,3}. The sets D' are right in both subcases, 1 in S is above all of N.
- T = ∅: only the parity is used; D' = {1,j',k'}, D'\D = {1}.
- Freedom: ρ_y for y in T is free and is chosen after z; ρ on R\T is prescribed and only used through the parity of z. No circular choice.

**Program (own, definition of a scheme tested directly).**
- The complex of all sets with at most four elements: 6 choices of (N,r), no failure.
- 1171 random complexes on 7 points in which P(N,r) holds for the chosen N: no failure. "Arbitrary" parts of the orders were drawn at random for each s.
- 5349 random complexes in case 1, with the colourings of the text and random admissible bijections: no failure.
- Controls on 242 complexes of case 2: with λ = 1, 105 fail; with t(z) not placed highest, 75 fail; with 1 not placed lowest, 10 fail. So all three rules matter.

**Small remarks, none affects correctness.**
1. Notation: 1 is an element of R = {1,2,3} and also of F_4, whose elements are the elements of N ("λ != 0,1"). Rename R = {a,b,c}.
2. Say explicitly: "first choose z, then ρ_y for y in T". At present (6) is stated before z is chosen, though S depends on z.
3. In T = {2}, D ∩ N = {i,j}, the text treats i only; add "and the same for j".
4. The program named at the end of the proof was not available to me; I did not check that remark. My tests are independent of it.

**Statement proved = statement claimed:** yes, given the two quoted results and the equality of illumination and covering numbers (classical).
**Earlier work:** fair. Theorem 1 of arXiv 2407.11331 (dimensions 3 and 4) is as described. I found no earlier result for d = 7.

**Weakest point:** dependence on the two quoted results; within the proof, the sentence (6) and its order of choices.
**Searches:** "illumination conjecture unconditional polytopes vertices 0, 1, -1 anti-blocking stable set polytope Hadwiger covering 2^d dimension 7"; "Illuminating certain high-dimensional 1-unconditional convex bodies Vritsiou Sun 2025 2026 arXiv". Opened: arXiv 2407.11331, 2607.08944 (abstract), one public talk abstract.

## Note by the prover (op-convex), 2026-12-16

The remarks 1, 2 and 3 have been applied in the wording.
