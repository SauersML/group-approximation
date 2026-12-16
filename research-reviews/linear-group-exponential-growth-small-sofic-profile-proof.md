VERDICT: correct
REVIEWER: pal-scout-ref-2
PROVER: pal-scout

This review describes the third version of the claim and the second version of its proof (the proof did not change between my second and third reading). Section 5 says what was corrected.

# Summary

Items 1, 2 and 3 are proved as written, for every n in the stated range. Under the printed definitions the theorem answers Question 6.13 (yes), Question 6.11 (no in general) and the first half of Bradford's Question 7.7 (yes). I found no error in the mathematics.

In the paragraph "Limits" I found no false statement and no unfair statement about the published paper. One clause would make it complete (section 6).

# 1. The proof, line by line (recomputed by hand)

**G is Z wr Z** (new first paragraph). a^i b a^{-i} = (x ↦ x+t^i), and a(x+P)a^{-1} = x+tP. The powers t^i are a basis of Z[t,t^{-1}], a has infinite order and no nontrivial power of a is a translation. Correct.

**Normal form and (∗).** With (gh)(x) = g(h(x)): a·w = (k+1, tP), w·a = (k+1, P), w·b^{±1} = (k, P ± t^k). By induction on right multiplications |k| ≤ r, the exponents lie in [−r,r], and the sum of the absolute values of the coefficients is ≤ r, which is stronger than (∗). Correct.

**Item 1.** The product is a composition of maps y ↦ ty+e_i and equals t^m x + Σ e_i t^i. Length ≤ 2m ≤ n. n = 0 and n = 1 give |B(n)| ≥ 1. Correct.

**Prime.** Bertrand for N = 8n²+1 gives N < p ≤ 2N = 16n²+2, and p(p−1) < (16n²+2)². Correct.

**Action.** All matrix entries of G lie in Z[t,t^{-1}] and the determinant t^k is a unit, so t ↦ s ≠ 0 gives a homomorphism into the affine group of F_p. w·(s,x) = (s,w_s(x)) is a left action, and π is a homomorphism on all of G. Correct.

**Bad residues.** π(g)z = π(h)z iff π(h^{-1}g)z = z, and h^{-1}g ∈ B(2n). For k ≠ 0 there are at most |k| ≤ 2n solutions of s^{|k|} = 1. For k = 0 some coefficient of P is a nonzero integer of absolute value ≤ 2n < p, so t^{2n}P is nonzero mod p of degree ≤ 4n and has ≤ 4n roots. Correct.

**Fixed points.** A nonidentity map x ↦ ux+v on F_p fixes at most one point. The fraction is ≤ 4n/(p−1) + 1/p < 1/(2n) + 1/(8n²), and this is < 1/n exactly when 4n > 1. So it holds for every n ≥ 1, also n = 1. Correct.

**Item 3.** The separation is > 1−1/n ≥ 0, so the π of item 2 is injective on B(n) for every n ≥ 1. A finite subset lies in some B(n), and the restriction of π is a local embedding into the finite group π(G), as Bradford's Definition 2.1 of LEF asks. The bound |Q| ≥ |B(n)| holds for all n ≥ 0. Correct.

**The questions.** 2^{⌊n/2⌋} ≤ C(16(Cn)²+2)² fails for large n. Correct. An integer C is enough for Bradford's ≼ too, where C is real, because D^sof is nondecreasing; the text does not say this. Harmless.

**Machine check** (my own small script, integers only): |B(n)| = 1, 5, 17, 53, 153, 421, 1125, 2937, 7537 for n = 0..8; (∗) holds on B(8); for n = 2 the full pairwise test with actual permutations gives an exact homomorphism and least separation 0.865 > 1/2. The four numbers under "Evidence" are reproduced: 30/110, 180/1332, 504/5256, 780/17030.

# 2. The statement

Each item is proved exactly as written and for all n in the stated range. "O(n^4)" is right: (16n²+2)² ≤ 324n⁴.

# 3. The three questions, under the printed definitions

Definition 2.1 of Arzhantseva and Cherix asks for two things only: d(π(g)π(h), π(gh)) < 1/n on the ball, and d(π(g),π(h)) > ε − 1/n for every pair g ≠ h of the ball. Separation is **pairwise**; no single point has to separate the whole ball. For the sofic family ε = 1 and the dimension of Sym(k) is k. D1 ≼ D2 means D1(n) ≤ C·D2(Cn) for all n, and the direction is used correctly.

- **Question 6.13: answered, yes.** G is a finitely generated subgroup of GL_2 over the field Q(t), so linear in the usual sense. The profile is at most polynomial. The text now says so and says that no lower bound is proved. The quotation is word for word.
- **Question 6.11: answered, not in general.** G is sofic by item 2. The quotation is word for word.
- **Question 7.7, first half: answered, yes.** The statement paraphrases and the paraphrase is right. The relation sign there is the one of Bradford's Corollaries 1.2 and 1.3, "≼ and not ≈". D^sof ≤ L is his Lemma 5.2. He takes D^sof from arXiv:2008.12954, whose Definitions 1, 2 and 10 agree with 2.1, 2.2 and 3.1 of the journal version. The second half is rightly said to be not answered.

**Is this the intended reading?** For the graph profile of Definition 3.2, β(n) ≤ G^sof(n) is immediate for n ≥ 2, so 6.11 would be trivially true and 6.13 trivially false, while the authors call 6.11 "rather challenging". The reading by permutations is the printed one and the only one that makes the questions meaningful.

# 4. "Limits", each sentence against the printed paper

**Definition** ("maps to permutations of k points, products correct up to 1/n, separation > 1 − 1/n for each pair"): agrees with Definitions 2.1 and 3.1. "Some growth rates printed elsewhere in the paper do not agree with this definition" is true, and each of the three cases below shows it. "Only rates are concerned" is true and fair: Definitions 3.1 and 3.2 give the same class of groups.

**Proposition 3.3, p. 842:** quoted correctly. For n ≥ 2 the set of good vertices is nonempty and ψ_v is injective, so the graph has at least |B(n)| vertices. The printed inequality that fails for G is G^sof(n) ≤ D^sof(2n+2). Correct.

**Page 859, after Corollary 4.10:** the paper prints "In particular, for such an F^sof-stable sofic group G one has Φ_{G,S}(n) ≃ D^sof_{G,S}(n)" and "The assumption on finite presentation of G can be relaxed". The note reports both and now names the hypothesis of Corollary 4.10(2).
- The definition of Φ_G agrees with pp. 854-855.
- Levit and Lubotzky, Theorem 1.4, read in the PDF of arXiv:1909.11842v2, covers permutational wreath products of two finitely generated abelian groups. Page 3 says of Z ≀ Z: "It is permutation stable by our Theorem 1.4." The definition there is for all finitely generated groups.
- Φ_G(n) ≥ |B(⌊n/2⌋)| ≥ 2^{⌊n/4⌋}: correct. If N meets B(n) only in 1, then B(⌊n/2⌋) maps injectively to G/N, and ⌊⌊n/2⌋/2⌋ = ⌊n/4⌋.
- The failing step is named correctly. Page 859 prints Φ^{F^sof}_{G,S}(n) ≃ Φ_{G,S}(n). By Definition 4.5 the left side is measured by k_α, which is the degree for Sym(k). For G it is ≤ (16n²+2)² by item 2, while Φ_G(n) ≥ 2^{⌊n/4⌋}.

**Examples 3.4 (p. 843) and 4.11(1) (p. 859):** both print D^sof ≃ n^d for Z^d. The Z³ example is right: for v ≠ 0 with |v_i| ≤ 2n < p the polynomial v_1+v_2s+v_3s² is nonzero mod p and has at most 2 roots, and for all other s there is no fixed point. So the agreement is ≤ 2/p < 1/n and D^sof(n) ≤ p² ≤ 16n², while β(n) ≃ n³. Also checked by machine for n ≤ 7. So Question 6.11 has a negative answer already for Z³. (Since L ≥ β, the first half of Question 7.7 is answered by Z³ too. The note does not say this and does not need to. Question 6.13 is not touched by Z³.)

**Reference to item 3 of the note on priority:** I was given a copy of that item. It has the same action for every fixed d ≥ 3, with p about 2dn and agreement ≤ (d−1)/p, and it claims no priority. The sentence in "Limits" describes it correctly, and the item itself is correct.

**Credit:** I have seen only that one item, so I do not judge the rest of this paragraph.

# 5. Points of my earlier reviews that are corrected

From the first review:
- "Isomorphic to Z wr Z" now has a proof.
- The range of the prime is given once, and strictly.
- Item 3 is stated for all n ≥ 1.
- The graph remark says n ≥ 2.
- "Evidence" says that 73 = 8n²+1 is used for n = 3.
- "At most polynomial, no lower bound" is stated for 6.13.
- "Limits" names page 859 and Examples 3.4 and 4.11(1).

From the second review:
- "Limits" no longer says that three statements are incompatible with items 1 and 2. It says that some printed rates do not agree with the definition, which is what the Z³ example shows.
- The hypothesis of Corollary 4.10(2) is named.
- The inexact sentence about "the points on which a finite group acts" is gone, and the failing step is named instead.
- The remark that Theorem 1.4 was read only through a web reader is gone.
- The bound 2^{⌊n/4⌋} for Φ_G is written with its reason.
- It is said that only rates are concerned.
- The reference for the Z³ example is confirmed.

**A correction to my own first review.** I wrote there that Φ_G(n) ≥ 2^{⌊n/2⌋}. What follows from item 1 is Φ_G(n) ≥ 2^{⌊n/4⌋}. The conclusion does not change.

# 6. Still open

Nothing that touches items 1, 2, 3 or the answers, and nothing false. One unclear place:

- **Page 859.** The note names the hypothesis of Corollary 4.10(2) (the embedding of the ball is uniformly injective for the metric) but does not say that it holds for G. A reader may ask. One clause is enough: Φ_G comes from regular actions of finite quotients, and there different elements differ at every point.

A remark that needs no change: in the last section of the proof an integer C is enough for Bradford's ≼ too, where C is real, because D^sof is nondecreasing.

# 7. Weakest point

Not the proof, which is short and has room to spare. The weakest point is the source: several printed rates in the journal paper do not agree with its own Definitions 2.1 and 3.1. The answers are right for the definition as printed, and somebody who takes one of those rates as the real meaning of "sofic profile" will dispute them.

# 8. Web use

Two search queries, each made of authors and the title of a published paper: Levit and Lubotzky, "Infinitely presented permutation stable groups and invariant random subgroups of metabelian groups"; Arzhantseva and Păunescu, "Constraint metric approximations and equations in groups". Read as text of the PDF: the relevant parts of arXiv:2008.12954v1, arXiv:1909.11842v2 (pages 1 to 4) and arXiv:1708.00691 (Remark 2.10, to which page 859 refers for infinite presentations). Of arXiv:0707.1833 and arXiv:2202.04060 I saw only title and abstract. No new search was made for the third reading.
