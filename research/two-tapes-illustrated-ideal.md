---
rg: 2
id: two-tapes-illustrated-ideal
kind: route
title: "Copies on a second tape are cheap, and a least-squares comparison of the two halves then makes two switches commute"
target: brin-2v-trivial-maps-to-matrix-ideal-quotients
requires: []
artifacts:
  - research/artifacts/two-tapes-illustrated/ideal.tex
---

The complete proof is the text `research/artifacts/two-tapes-illustrated/ideal.tex`, "A group with no finite matrix imitation", all sections. This route stands for exactly the file with SHA-256
`b004fd35145ff8b1530c7a8a15e3b95eb81c246f02877294c61e51f7b9522d72`. If the file changes, the review has to be confirmed for the new version.

**Order of the proof.**
1. *Collapse in mean square* (Proposition 2, Sections 4 to 7). If unitary matrices are put in place of finitely many generating switches, and every fixed word that represents the identity tends to the
   identity in normalized Hilbert--Schmidt norm, then so does every generator.
   - A fixed element can be run behind all `2^m` addresses of length `m` by a word of length `O(m+1)` (Lemma 3). This gives strong smoothing (Lemma 4) and lets one leave out one of `n` rooms at small cost (Lemma 5).
   - Two halves of the square predict each other's products by least squares. Leaving out one room shows that hiding one more move costs almost nothing, and the cost is a sum of squares. So two switches that do not commute would have to commute.
2. *All thresholds at once* (Section 3). There are finitely many identity words `w` and one integer `C >= 1` such that, for unitary tuples `U` of every size and all `t >= 0`, the number of singular values of
   `U_s - I` above `Ct` is at most `C` times the largest number of singular values of `w(U) - I` above `t`.
3. *Ideals* (Section 1). Lift the images of the generators to unitaries in `A`; each error `w(U) - I` lies in `J`. By step 2, `U_s - I` is a finite sum of terms `P (w(U) - I) Q` with bounded `P` and `Q`. So it lies in `J`, which need not be closed.

**Published facts used.** `2V` is simple (M. G. Brin, Publ. Mat. 54 (2010), 433--439, https://arxiv.org/abs/0904.2624) and finitely generated (Fluch, Marschler, Witzel and Zaremsky, Pacific J. Math. 266 (2013), 283--295,
https://arxiv.org/abs/1207.4832); see `brin-groups-nv-are-fp-and-simple`. The reviewer did not check these two sources. Both facts have Lean proofs in this repository: `isSimpleGroup_brinTwoV` and
`exists_finite_involutions` in `GroupApproximation/TwoTapes/`.

**Reviews: three of three done.** `research-reviews/two-tapes-illustrated-ideal.md`, and two blind ones, `research-reviews/two-tapes-illustrated-ideal-second.md` and `research-reviews/two-tapes-illustrated-ideal-third.md`. All are by AI agents of the same program who are not authors. No human expert has checked the proof. The theorem is also proved in Lean (`brinTwoV_noImitation` in `GroupApproximation/TwoTapes/Main.lean`, commit 931aff432).
