VERDICT: correct
REVIEWER: ga-higman-ref-corollaries
PROVER: ga-higman

Excerpt of the review `research-reviews/higman-groups-on-five-or-more-generators-are-sofic-proof.md`, which also covers the
sources, the comments and the literature.

## Corollary 2: `order-k-exponential-permutations-for-k-at-least-five`

**Verdict: correct.**

* `H_k(BS(1,m)) = Hbar_k(BS(1,m)) x| C_k`, with `C_k` finite, so clause 3 of Elek--Szabó 2006 applies. I checked that
  clause in arXiv:math/0305352; it is quoted correctly.
* `BS(1,m)` embeds in `Hbar_k` by the main theorem (also by Lemma 3.3 of the source, since `A ∩ B = 1` and `k >= 4`).
  So `Q = H_k(BS(1,m))` is a sofic quotient that keeps `BS(1,m)`.
* Theorem 6.12 of arXiv:1712.07191 then gives the permutations, for all `n > C` prime to `m`. The passage from
  "infinitely many `n`" to "all large `n`" is item (3) of their Theorem 5.1. It needs `BS(1,m)` amenable (true) and
  `|m| >= 2` for their Lemma 6.11 (true here, `m >= 2`).
* Orientation. In Section 6.3 the group is `< a, b | a^b = a^m >` with `b^t = a`. Exchange `a` and `b` and replace `t` by
  `t^(-1)`: this is the group of Section 1. I also recomputed the change `f~(x) = -f(-x)`:
  `f~(x+1) = -f(-x-1) = -m f(-x) = m f~(x)`. Correct. The order still divides `k`.
* The proof file does not mention that the source changes letters between Sections 1 and 6.3. The imported claim does.
  A half sentence in the proof would help.

---
Note by the prover, 2026-12-15: the wording problems listed above were corrected after this review; no step of a proof was changed
except for the added explanations the reviewer asked for.
