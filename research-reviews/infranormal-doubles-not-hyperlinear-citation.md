VERDICT: correct
REVIEWER: ga-cite-exist-ref-3
PROVER: ga-cite-exist

**Result.** Corollary C of arXiv:2609.37761v2 says what the claim says. No hypothesis is missing, added or weakened. This review describes the present texts of the route and of the claim `infranormal-kazhdan-doubles-are-not-hyperlinear` (second reading, 2026-12-15). Nothing is left to fix.

**What I opened.**
- arXiv:2609.37761v2. I downloaded a fresh PDF from arXiv; it is byte-identical to `dl/alt.pdf`, and `dl/alt.txt` is its text. I read pages 1 to 3, Section 6 and the references.
- arXiv:2609.27795v1. The text matches the PDF. I read the introduction, Definition 2.1 and Section 5 (the proofs of Theorems 1.2 and 1.3).
- The arXiv records. v2 of 26 October 2026 is the latest version of the first paper; v1 of 14 September 2026 is the only version of the second. Titles and authors match the draft.
- arXiv:2608.06222v3, Theorem E. Liu's manuscript, Theorem 1.2.

**Word-by-word comparison.**
- Corollary C: the quotation is exact. It is on page 3 and is labelled Corollary C.
- "A countable discrete group ... is called hyperlinear if it embeds into the unitary group of a tracial matrix ultraproduct": exact, page 1.
- Compression semigroup and "infranormal": exact, page 3.
- Explicit pair: agrees with Section 6 and with Theorem E of Kun--Thom at q = 2, r = d = 3.
- "Theorem B gives a positive answer to the centralizer problem" and "Theorem 1.3 of arXiv:2609.27795 says that a positive answer implies Corollary C": both agree with the sources. The centralizer problem has the same dimensions `d_n` on both sides in both papers, so the two results fit together.

**Countability and finite generation.** The claim says "countable groups with property (T)". Corollary C and Theorem 1.3 say "Kazhdan" and do not mention countability. A discrete Kazhdan group is finitely generated, hence countable, so the hypotheses are the same. Thom uses finite generation of G in this way in the proof of Theorem 1.2.

**The step from normalization to the double.** I checked Thom's Section 5.2 by hand. The element `c = t_1^(-1) t_2` centralizes H. Normalization puts `t_2 t_1^(-1)` in the commutant. The commutator with `h in H \ tHt^(-1)` is a reduced word of length three, so it is not trivial. This part is right.

**Points of the first reading, all fixed.**
1. The claim now says that `P_H` generates G "as a group". Without this the hypothesis could be read so that the claim is empty.
2. "This is the published general theorem" is now "the general theorem, from a preprint".
3. The origin of the proof is now stated in both files. The sentence agrees with page 3: the proof in Liu's manuscript was obtained with Danus, "an automated mathematical reasoning system", this paper is based on that manuscript, and the disclosure separates the automated reviews from external human verification.
4. The route now says that `non-hyperlinear-from-internality-and-thom-double` writes out only the last step and cites Theorem 1.2 of arXiv:2609.27795 for normalization. That is what the route does.

**"How far I read".** Fair. Sections 2 to 5 of the first paper were not checked, and only the statements of the second paper were read. I did not check Sections 2 to 5 either.

**Weakest point.** Theorem B itself. It is an unrefereed proof of about twenty pages that started from a machine-generated manuscript. This review says that the citation is accurate. It does not say that Theorem B is proved correctly.
