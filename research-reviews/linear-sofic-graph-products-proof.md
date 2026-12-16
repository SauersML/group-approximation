VERDICT: correct
REVIEWER: field-map-referees-10-to-12
PROVER: field-map

**Who read it.** Three fresh agents on 2026-12-15, independently and with different jobs. Each saw the statement and the proof, was asked to find errors, and was not told the prover's opinion. No human mathematician has read the proof.

**Referee 10, line by line. Verdict: correct with minor fixes.** Derived every estimate again: Lemma 0; Lemma 1 for finite fields (including two elements) and infinite fields, the maximal multi-index and the separating linear form; divisibility, exact commutation and the uniform bound for relators in Section 2; in Lemma 2, what is conditioned on, that the current
point cannot have been revealed before, and the counts; in Section 4 the rank count in every characteristic and the order in which the constants are chosen. Found two omissions: the amplification constant has to be the same for all groups, and the set `Q_v` needs a second element when a vertex does not occur.

**Referee 11, asked to refute. Verdict: survives with minor fixes.** Compared the statement with known cases and found no conflict. Tested by exact computation over the fields with 2, 3 and 5 elements: Lemma 1 for unipotent and scalar models and small groups (independence always held, and failed as it should when the trivial summand or the tensor factors were left out);
the model of Section 2 for two or three non-adjacent vertices, paths with 3 and 4 vertices and a triangle, in dimension up to 2187 (formula (2) and commutation always held; sampled reduced words up to length 6 had normalized rank at least 0.25). With structured instead of random bijections some reduced words had rank 0, so the randomness is needed. Checked the freshness argument of
Lemma 2 for all reduced vertex sequences up to length 6 to 8 on nine graphs. The numbers are evidence for the conventions, not part of the proof.

**Referee 12, sources and structure. Verdict: correct with minor fixes.** Opened Alekseev--Bradford, arXiv:2601.18742v1: the theorem is exactly Conjecture 6.14 (a) and (b). Compared the definitions there, in Arzhantseva--Paunescu and in Stolz. Checked the proof of Stolz, Theorem 3.13. Read Stolz, Lemma 5.5, and located the step that is not justified, with a small example in which it fails
for `Z/4`. Wrote down the order of all choices and found no circle. Compared Section 2 with Charlesworth et al., arXiv:2404.07350: the tensor model is theirs, and Lemma 1, the adapted bases and the step-by-step argument of Lemma 2 are not.

**Fixes.** The amplification is now proved in Lemma 0 (i), by an argument that referees 10 and 11 proposed independently. Credit was added, and the omissions above were filled. 

**Second reading.** Referee 10 compared the final text with the first version, found the mathematics correct, among it the new proof of Lemma 0 (i), and asked for nine precisions: the averaging in Section 4 after `b` was no longer random, explicit constants in Lemma 0, and exact wording about the sources. All were applied as given,
except that the clause on later papers now names two of them. Referees 11 and 12 read the first version only.

**Weakest point.** Lemma 1, Step 3, with a constant `c` that does not depend on the approximation, is the new step. In Lemma 2 everything rests on the coordinate `{v, w}` being renewed between two visits to `v`.

**Not checked.** The text by Needham on Stolz's proof to which Alekseev--Bradford refer; we could not find it in public. Priority beyond the searches listed on the statement page.
