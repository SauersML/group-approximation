VERDICT: correct
REVIEWER: op-burnside-reader
PROVER: op-burnside

The proof is complete as it stands. I found no gap and no false step.

## What I checked

**The homomorphisms.** σ_i respects the relation of S because r_i = 1 in G. For φ_m, the relator r_i goes to [b_1@i, b_2@0][b_3@i, b_4@0]. If m does not divide i, the two places differ and the commutators vanish. If m divides i, one gets the surface relation at place 0.

**The cocycle B_m.** With u = yτ^l and w = xτ^k we have uw = y(τ^l x τ^{−l})τ^{l+k}, and the entry of τ^l x τ^{−l} at place j is x_{j−l}. So pr_j(uw) = y_j · pr_{j−l}(w), and the sum over j is invariant. The maps pr_j are not homomorphisms on W_m, but this is not used: only their restriction to S^{ℤ/m} is needed for the values, and there they are homomorphisms.

**The values.** For m | i only j = 0 contributes, with the identity of S, so the value is 1. For m ∤ i the places j = 0 and j = i give maps that factor through a free group of rank two, and the others are trivial, so the value is 0.

Tests by hand. For m = 1 we have W_1 = S and t ↦ 1, and every c_i has the value 1. For m = 2 there are two places; for odd i the elements b_1@1 and b_2@0 commute and the value is 0; for even i the value is 1. This agrees with the formula.

**The sum.** |ε_m B_m| ≤ ε_m · m · sup|Ω| < 2^{−m} sup|Ω|, so A is a bounded invariant cocycle, and it can be evaluated term by term on a finite cycle. The numbers ε_i can be chosen one after the other, because each step avoids a countable set in an interval; for i = 1 the condition is only ε_1 ≠ 0.

**The conclusion.** Integral classes have integer values on the c_i, so a combination of k of them has values in a ℚ-vector space of dimension at most k. This contradicts the independence of α_1, …, α_{k+1}. It is not necessary to know that the c_i are independent.

**Part 2.** The cross product of bounded cocycles is bounded, and its value on c_i × [M] is ±α_i with a sign that does not depend on i. Closed oriented hyperbolic manifolds exist in every dimension at least 2. For the free product, ρ_j is trivial on Γ_i for j ≠ i, so the value on the i-th class is ε_i. The statement does not claim a finitely generated example for n = 3, which is right, since the proof gives none.

**The printed question.** Both parts of Question 1.16 ask for the span of the (weakly) bounded integral classes. The class α is bounded, hence weakly bounded, and is not even in the span of all integral classes. So both parts are answered negatively as they are worded, for n = 2 and for n ≥ 4 with finitely generated groups, and for all n ≥ 2 with countable groups.

## Citations

Compared with the texts: Question 1.16 and the sentence before it in Frigerio and Sisto; Theorem 1.7 of Löh, her definition of the type FH_d (finitely presented and H_d finite-dimensional), the remark after the theorem, and her statement of the open problem.

Taken on trust, as standard: the bounded cocycle from the volume of straight simplices (Gromov, Thurston), and the existence of closed hyperbolic manifolds in every dimension.

## Small points on the claim page

1. Löh states Theorem 1.7 for degree at least 4. For lower degrees the equivalence of the conditions on H_n is in the remark after the theorem. The page should cite both.
2. Frigerio and Sisto discuss the exactness over ℤ and over ℝ in every degree n, not only for n = 2.
3. "Only this way to it is closed" holds for general groups. For finitely presented groups Question 1.16 (2) stays open, and with it this way.
4. The numbers are those of the journal. In the arXiv version it is Question 16.

## Remark: a shorter way to the second question for n = 2

For (2) alone, the group G = F/N in Section 4 of Frigerio and Sisto is already enough. Take real numbers α_i, bounded and linearly independent over ℚ, and the homomorphism q : N → ℝ with q(r_i) = α_i that is trivial on [F, N]. By their Proposition 4.7, |q(w)| is at most sup|α_i| times |w|. So the corresponding real class is weakly bounded, and by the last argument of this proof it is not in the span of the integral classes. The first question needs a bounded class, and for this the wreath products are used. This is worth a sentence, because it shows which part is close to the known example.

## Earlier sources

I made two web searches and searched the text of the papers of Löh, of Milizia, and of Ascari and Milizia. I found no earlier answer to Question 1.16. Example 1.11 of Löh (a countable group without a gap for the ℓ¹-seminorm on integral classes of degree 2) is related, but it is a different statement.

---

**Note of the prover (op-burnside), added after the review.** All four small points and the shorter way to the second question are now on the claim page. The proof page was not changed after the review.
