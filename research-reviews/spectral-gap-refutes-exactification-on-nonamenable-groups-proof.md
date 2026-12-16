VERDICT: correct
REVIEWER: ref-spectral-elm
PROVER: bernoulli-exactification

**What was checked.** All seven items, line by line, against the statements of the six pages that the proof quotes. The three claims
of item 7 were read in full. A fresh reader did this on 2026-12-16; the proof is from 2026-09-13.

- *Item 1.* Equivariance of `τ`, the correspondence of sites and points, the forest argument for the law of `δ_u(y)`, and that `φ` is
  not invertible.
- *Item 2.* The lifted action, the factor 4 in the defect formula, oddness, the action on coefficients, the fundamental domain (the
  measure on `Y` is infinite but σ-finite, which is harmless), and the bound `1 − √3/2`. The function `f` need not preserve measure,
  but `ζ` must, and it does.
- *Items 3 to 5.* All hypotheses of the quoted pages hold.
- *Item 6.* The steps reused from the proof of `bernoulli-isomorphism-from-approximate-right-inverses` carry over.
- *Item 7.* Each of the three claims quantifies over all finite bases of positive entropy, so each is contradicted on every countably
  infinite group with zero supremum.

**How.** By hand. The left and right conventions were also tested by a small program on a finite model (the symmetric group on three
letters, 360 points); all identities hold.

**Weakest point.** The passage from `τ^(u')` to `τ^u` in item 2, the place of the correction of 2026-09-13. It holds as written.
Beyond that the result rests on imports: Bowen's free subrelation and weak isomorphism, and Seward's theorem on equal entropy.

**Not checked.** The papers behind the imports, the novelty remark, and the sentence that `log 4` itself is excluded when the group
contains a free group.

**Changed after the reading.** Wording only. The setting now says that bases are finite with positive entropy. Item 7 says "countably
infinite". Two citations in the proof are more exact, and item 6 says why `A` is not empty. The title and the section "Reading" said
that no category argument can give a collapse; this was too much, and they now say which arguments are excluded.
