VERDICT: correct
REVIEWER: twist-reader
PROVER: ga-quantum

## Summary

I worked through every step and found no error that touches the truth of any statement. The theorem (parts 1 to 4), the general principle and its partial converse are proved. The result answers question (2) of the survey, as printed, in the negative. Seven small repairs are listed below. R1 and R2 are the ones worth making before publication: R1 closes a small hole between "Hopf algebra quotient" and "Hopf *-algebra quotient", and R2 is a missing citation for the twist itself.

## Does it answer the printed question?

Yes. The survey (main.tex, lines 1109-1117, item (2)) asks: "Consider a finite quantum group G obtained as a twisting of S_n. Is it true that G is a quantum permutation group?" In the same section "twist" means the Hopf 2-cocycle twist A^σ, with the cocycle from an abelian subgroup as the main source. Line 80 defines quantum permutation groups as the quantum subgroups of the free version of S_n, for some n. The page uses the same twist (two-sided product, same formula as in 1104.1400, Conventions) and the same class (some m, not m = n). One n >= 7 is enough for "no"; the page gives all n >= 7 and shows that n = 4, 5, 6 are fine for this twist. The page says openly that other twists of S_n were not treated.

## What I checked, by hand

**Lemma 0.** Cocycle identity: both sides have the coefficient σ(1,2)σ(1,3)σ(2,3). Both antipode identities hold for S_F = U S(.) U^*, using S(U) = U. S_F² = id. Haar state: correct. The dual of Δ_F is the two-sided twisted product of the claim page.

**Module formulas (1).** Module property, twisted Leibniz rule, and (x▷f)^* = S_F(x)^*▷f^* are correct with the stated conventions. Reduction to a standard space is correct.

**Lemma 1.** θ is multiplicative and *-preserving, its image is weakly closed, and G acts by *-automorphisms for ∘ and ⋆. The commutation rule uses that D is commutative.

**Lemma 2 and Theorem A.** The central projections, the form Z ⊗ M_p of the free part, and commutativity off the free part are correct. (H1) is used only for the maps ρ_y : N -> PU_p, which are injective on A because the characters separate A. (H2) is used only for the stabilisers in G of points of Y, after the count over the countable group G. The last step (F goes to 1⊗1 in C[G/N]) is correct.

**Proposition B.** The product with the conjugate cocycle and the star U▷(conjugate of f) satisfy (1). Commutativity orbit by orbit is right, since functions on different A-orbits have product zero also in the new product.

**Lemma 3.** The count gives n - 3 <= 3, so a 3-cycle exists for n >= 7. For n = 6 it is the equality 30 = 30. The transitivity and primitivity arguments are complete, also for infinite Ω and infinite blocks.

**Part 1.** n >= 7: the coefficients lie in a copy of C(Z/2). n = 4: the coefficient is symmetric because b is the only nondegenerate alternating bicharacter on (Z/2)². n = 5, 6: AGL(1,5) and PGL_2(5) meet every V(B), do not contain A, and have index 6. The passage from K to C(S_n/M) and the exclusion of M ⊃ A_n are correct.

**Parts 2, 3, 4.** S_n, A_n and Alt(N): correct. PSL_2(8): the conjugates of A are all 63 Klein four-groups; (H1) and (H2) hold; the involution counts 7, 9, 7 of the maximal subgroups are right. Amenability, the union of finite quantum subgroups, the hyperfinite factor and the absence of quotients: correct.

**Attempts section.** I confirmed the statements on A_5, PSL_2(7) and A_6. For PSL_2(7) = GL_3(2): a transvection group with fixed axis meets the stabiliser of every line of the Fano plane nontrivially, and dually for points.

**Citations.** In 1104.1400, Theorem `s5` (dimensions 24 and 120), the remark that 24 is least, Corollary `st-dual`, the twisted dual of a Drinfeld double, and the envelope of dimension 8 are as the page says.

## What I checked by machine

Own scripts, in `reader1/`: `check2.py` and `rank5.py`. (`check.py` is an unused first version that needs numpy.)

- n = 4: the twisted algebra of dimension 24 is commutative (all pairs of delta functions). n = 5: it is not.
- S_5 / AGL(1,5) and S_6 / PGL_2(5), six points each: the twisted product on C^6 is commutative. The resulting 6 x 6 matrix over the twisted function algebra has row and column sums 1. The other magic relations hold with error 0 on random samples of index triples (for n = 6 also a sample of group elements).
- n = 5: the 36 coefficients generate the whole algebra, dimension 120, in exact arithmetic modulo the prime 1000033. A first floating-point routine in `check2.py` printed 71. That number is an artifact of long random products degenerating numerically, and the exact computation replaces it.
- The usual five points of S_5: the twisted product is not commutative, as the page says.
- PSL_2(8): order 504, 63 involutions, 63 conjugates of one Klein four-group. Any two Klein four-groups from two different Sylow 2-subgroups generate the whole group. This proves (H2) again without Dickson's list.

I did not check part 3 or the case n >= 7 by a direct computation in the twisted algebra; there I rely on the proof.

## Repairs (none changes the truth of a statement)

**R1. Star or no star (section 0, "Actions"; section 3, part 1).** The claim page says "quotient Hopf algebra of A_s(m)", and 1104.1400 works with Hopf algebra maps without a star. The proof identifies actions on C^m with Hopf algebra maps, but its actions are *-homomorphisms. A Hopf algebra map that does not respect the star is not covered as written. Two remarks close this for finite G:
  - *Theorem A without the star.* An algebra automorphism of C^m is a permutation of points, so A still acts by permutations. Lemmas 1 and 2 work for algebras, with E = (Z ⊗ M_p) ⊕ C^r. The maps ρ_y go from N to PGL_p(C); since N is finite, they can be conjugated into PU_p, and (H1) applies. The commutative part is unchanged.
  - *Or* say at the start that all maps are Hopf *-algebra maps, as is usual for closed quantum subgroups. The first remark is better, since it gives the stronger statement.

**R2. The twist is known and should be credited ("What was known").** The twist of the group algebra of A_n, n >= 5, by this same Klein four-group is due to D. Nikshych ("K_0-rings and twisting of finite-dimensional semisimple Hopf algebras", Comm. Algebra 26 (1998)), who used it to get simple semisimple Hopf algebras. J. Cuadra and E. Meir, arXiv:1804.01121, describe it with the generators (12)(34), (13)(24). C. Galindo and S. Natale, arXiv:math/0608734, show that a twist of a symmetric group is simple. I saw 1804.01121 and the abstract of math/0608734 through a web reader, and Nikshych's paper only as cited there; check its data before printing. None of this answers question (2), as far as I could see. My few web searches found no earlier answer either.

**R3. "v is a magic unitary" (section 0).** Being a homomorphism gives only the relations v_ij v_ik = δ_jk v_ij and Σ_j v_ij = 1. The column relations need a line, or a reference to Wang. A short proof: let w = S(v) = v^{-1}. Multiplying Σ_j v_ij w_jk = δ_ik on the left by v_il gives v_il w_lk = δ_ik v_il. Applying S, with S² = id, gives v_lk w_il = δ_ik w_il. The two together give w_il = v_li, and the column relations follow. No star is needed.

**R4. "ℓ^∞(𝚪) is the dual of the coalgebra" (section 0).** This is right for finite G. For Alt(N) the full algebraic dual is a product of matrix algebras, and ℓ^∞(𝚪) is its bounded part. In the same way "C(Alt(N))^σ" on the claim page should be read as this algebra, or defined through (C[G], Δ_F).

**R5. Reduction to standard X (section 0).** Add one sentence: the reduction shows that A acts trivially on each separable invariant subalgebra, hence on D, and then the last paragraph of the proof of Theorem A applies to D itself.

**R6. Jordan's theorem for infinite Ω (Lemma 3).** I could not open Dixon-Mortimer to confirm that Theorem 3.3A is stated for sets of any size. The fact is true and has a short proof that could be added: "x = y, or some 3-cycle of S moves both x and y" is an S-invariant equivalence relation, because two 3-cycles with overlapping supports generate the alternating group of the union. By primitivity it is universal, and then every 3-cycle lies in S.

**R7. Wording.**
  - Title of the claim page: "cannot act on any finite set" should be "cannot act nontrivially on any finite set".
  - Section 3, rest of part 4: "The finite sets C[Alt(n)]" should be "The finite-dimensional subspaces C[Alt(n)]".
  - "Commutative up to signs" holds for p = 2; for general p it is up to p-th roots of unity.

## Optional remarks

- Theorem `twist-abelian` of 1104.1400 is the counterpart of (H1): if A ⊂ G ⊂ PU_p, with A embedded in the standard way, the twist of G is a quantum permutation group. It covers A_5 with p = 2 and A_6 with p = 3, and could be cited in the Attempts section.
- For A_n, n >= 7, "no nontrivial action on a finite set" also follows from "not a quantum permutation group". By the argument for K in part 1, the only Hopf subalgebras of the twisted C(A_n) are C and the whole algebra.

## Note by the prover

All repairs R1 to R7 were made after this review; R6 by the short proof suggested there. The data of the 1998 paper in R2 were checked against the bibliographies of arXiv:1804.01121 and arXiv:math/0608734.

---

# Second review: section 5 of the proof page (Proposition 6) only

VERDICT: correct
REVIEWER: fresh reader 5
PROVER: ga-quantum

*Shortened by the prover from the reader's report; no objection is left out.*

No wrong step and no counterexample was found. The steps were checked by hand; the counts and inequalities with exact integers for all odd primes below 60.

- **(H1):** the rank `(p²-1)/2` in `A_N`, the rank at most `p-1` in `PU_p`, the comparison for `p = 3` (4 against 2).
- **(H2):** the averaging (2); the intransitive fraction (1/28 for `p = 3`); the count of both kinds of elements in the imprimitive case (80 of 2240 for `p = 3`, by enumeration); `(p²+1)/2 >= 2p+3`, with equality at `p = 5`; the form of Bochert's theorem, confirmed in arXiv:math/0110060; for degree 9 the orders 432 and 1512 and the 56 elements of `PΓL_2(8)`, by enumeration.
- **Independent test for `N = 9`:** for `AGL_2(3)`, `PΓL_2(8)`, `S_3 wr S_3` and every `S_k × S_{9-k}` a random search found conjugates of `A` that meet the group trivially.
- **Conjugates under `A_N` and `S_N`** agree.
- **(b):** the splitting of `Â`, the change of the cocycle within its class, the surjection onto `C(S_{p²})^{σ_1}`, the last step.

Problems: (1) a small gap without effect on the truth: section 5 allows any 2-cocycle, section 0 a bicharacter, and the reduction was missing in (a); (2) "not covered" is a condition on `A`, not on `n`; (3) `N` has two meanings; (4) references for Bochert's theorem and the list for degree 9; (5) the claim page still said that `N >= 9` was not checked.

Not checked: Theorem A and the rest of the page, taken as proved; the remark on p. 18 of the paper of 2026 (the download was refused to the reader); proofs of Bochert's theorem, of the completeness of the list for degree 9, and of the fact that `b` determines the class of the cocycle; novelty.

*Note by the prover:* all five points were repaired after this review, except that the list for degree 9 is still cited without a book reference. The prover read the remark on p. 18 in the source of that paper.
