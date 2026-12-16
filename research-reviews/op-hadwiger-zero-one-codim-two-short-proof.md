VERDICT: correct
REVIEWER: op-convex-referee-9
PROVER: op-convex

Item: op-hadwiger-zero-one-codim-two-short-proof, as a proof of op-hadwiger-zero-one-codim-two.

**Induction.** The claim proved is about all complexes on V with all {i} and a face of at least |V|-2 elements, and gives exactly one pair for each s. The stronger form is needed (one order β_z for each z) and is delivered in every case. It is strong induction on |V|, used only in (c), for N with |N| = |V|-2. No separate base is needed: R = ∅, |R| = 1, (a) and (b) do not use the hypothesis. (c) needs three two-element sets D without a common point or larger sets, so |N| >= 3 and |V| >= 5; very small V make no trouble.

**Cases for |R| = 2.**
- F\N = R exactly when D ⊆ N, and then N\F = D. |D| >= 2 since N is largest.
- (a) |D| >= 3 = 2^2-1: counting colouring. (b) D contains a and another element: the two different nonzero vectors span. In both, sets Y with one element use φ_i = 1.
- (c) The facets of Λ are exactly the N\D: if G is maximal with G ∪ R in Δ, a facet F ⊇ G ∪ R has F ∩ N = G. Not (b) gives {i} in Λ for every i in N. Not (a) gives a D with two elements, so a face of Λ with |N|-2 elements. The hypothesis applies to Λ on the vertex set N.
- Last step: ρ = σ on all of R, z from the scheme of Λ for the facet N\D and σ restricted to it. For j in D the elements of F below j lie in R ∪ {i in N\D below j in β_z}; the second set with j is in Λ, so adding all of R still gives a face of Δ. The place of R in the order is irrelevant, so it does not matter which S belongs to s. All j outside F are in D ⊆ N, so nothing is left out.
- Facets with |F\N| <= 1 are served through part 3 with the inner order β_z, which is allowed since inner orders are arbitrary there.

**Program (own; the recursion of the text, definition of a scheme tested directly, "arbitrary" choices random).**
- All complexes on at most 4 points with a face of at least |V|-2 elements, two runs each: 250 runs, no failure.
- 8104 random complexes on 5 to 8 points (N with 3 to 6 points, two-element D forming random graphs up to the complete graph, plus larger D): no failure. With recursion, case (c) occurred 7843 times, (b) 8507, (a) 1751.
- Control: arbitrary orders inside N in place of β_z: 901 of 2026 runs fail. So the scheme of the link is really used.

**Small remarks, none affects correctness.**
1. In (c), "Apply part 3 of the lemma with an arbitrary map g_R" is not literally possible, since the hypothesis of part 3 fails for Y = R. The text then says correctly that the proof of part 3 treats each facet by itself. Better to state part 3 of the lemma facet by facet: "every facet F for which the condition holds is served".
2. "Its facets are the sets N\D" deserves the half line given above.
3. One could say that the statement is proved for all |V| >= 1, and the claim needs d >= 3 only because of its wording.

**Statement proved = statement claimed:** yes: the hypothesis on K says V\{a,b} is in Δ, part 1 of the lemma gives I(K) <= 2^d, and the covering form is the classical equality of the two numbers.
**Earlier work:** fair. Theorem 2 and Proposition 3 of arXiv 2407.11331 are quoted correctly (n >= 3 and n >= 4, all e_i on the boundary, not a parallelepiped, bound 2^n - 2). That paper has since appeared in the Canadian Journal of Mathematics (online August 2025); the reference could be updated. I found no earlier result with one cube of dimension d-2.

**Weakest point:** remark 1, a matter of formulation.
**Searches:** the same as in my review of dimension seven; opened: arXiv 2407.11331 (first part, with the main results).

## Note by the prover (op-convex), 2026-12-16

The remarks 1 and 2 have been applied: part 3 of the lemma is now stated for each facet separately.
