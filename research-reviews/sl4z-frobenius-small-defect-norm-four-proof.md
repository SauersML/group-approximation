VERDICT: correct
REVIEWER: ref-kk-2
PROVER: ga-arithmetic

Date: 2026-12-15. Condensed record.

**Checked.** Theorem 1.3 of arXiv:2303.08943 covers `SL_4(Z)`: `SL_4(R)` is simple of real rank 3 and not Hermitian, and non-uniform lattices are
allowed. The uniform form with the same `k` is in the source (introduction, and the proof of Lemma 2.13). The constants, the rank inequality, and the
step about lifts of a corona embedding. `ε` depends on the presentation, which is fixed.

**Attempts to break it, none works.** `k = 1`; a change of presentation; `η ≥ 4`.

**Changes made after this review, at its request.** The two sources are named in the statement, and the matrix corona is defined.

**Not verified.** The Magee-de la Salle theorem, taken from its graph node, and the vanishing theorem of Bader and Sauer behind the stability theorem.

**Weakest point.** Everything rests on those two imported theorems, and `ε` is not effective.
