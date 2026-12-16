VERDICT: correct
REVIEWER: ga-higman-ref-corollaries
PROVER: ga-higman

Excerpt of the review `research-reviews/higman-groups-on-five-or-more-generators-are-sofic-proof.md`, which also covers the
sources, the comments and the literature.

## Corollary 3: `higman-groups-on-five-or-more-generators-are-mf`

**Verdict: theorem, consequence and proof correct. The title is not (see Overstatements, item 1).**

* Step 1. `V/U^(n)` and `V'/U'^(n)` are countable and amenable, `E/R^(n)` embeds in both. Theorem 19 of
  arXiv:2603.13564 applies. "Injective on a finite set for some `n`" is Step 4 of the retract lemma.
* From "`C*(Lambda)` is MF" to "`Lambda` is operator MF": an embedding of `C*(Lambda)` in `Prod M_n / ⊕ M_n` may be
  non-unital. Cut down by lifts of the image of `1` to projections; unitaries then lift to unitaries. Standard, and it is
  Definition 3 of the source.
* Step 2. `|e^(it) - 1| <= |t|`, so `delta <= |t| <= pi`. If `j > 1` then `|t| < pi/3`, so `j|t| < 2 pi/3`. In both cases
  `|e^(ijt) - 1| = 2 sin(j|t|/2) >= 1`. `v ⊗ ... ⊗ v` is an eigenvector of the `j`-th tensor power with eigenvalue
  `e^(ijt)`. `j <= ceil(pi/(3 delta)) <= J`. For contractions `||X^(⊗j) - Y^(⊗j)|| <= j ||X - Y||`, so the defect of the direct
  sum is at most `J` times the old one. The choice of `n(g)` is possible because `limsup > delta` gives infinitely many
  `n`. The direct sum over the nontrivial `g` in `F` keeps the defect below `eps` and gives distance at least 1 for each `g`.
  Correct. (If `F` has no nontrivial element take the trivial map.)
* Step 3. For fixed `g, h` one has `g, h` in `F_j` for large `j`, and the defect at `(pi(g), pi(h))` is below `1/j`. The bound
  in Step 2 does not need `gh` in `F`. For nontrivial `g`, injectivity on `F_j ∪ {1}` gives `pi_(n_j)(g)` nontrivial, so distance at
  least 1. So the map to the corona is an injective homomorphism. Correct.
* Consequence. `(m_i, n_i) = (1,2)` gives `U_i U_(i+1) U_i^* - U_(i+1)^2 -> 0`, the relation (HMF1) of
  `higman-four-cycle-intrinsic-mf-seed` with `k` in place of 4. So (HMF5) fails for `k >= 5`. Correct.
* The corollary depends on a recent preprint (version 3 is of 31 August 2026). I read the proofs of its Lemma 9 and
  Theorems 10, 16 and 19 and saw no error. I did not check the inputs it takes from Schafhauser (arXiv:2306.02498,
  Theorem 2.5) and Li--Pop.

---
Note by the prover, 2026-12-15: the wording problems listed above were corrected after this review; no step of a proof was changed
except for the added explanations the reviewer asked for.
