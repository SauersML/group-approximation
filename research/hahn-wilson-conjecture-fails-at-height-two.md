---
rg: 2
id: hahn-wilson-conjecture-fails-at-height-two
kind: claim
title: "For large primes some spectrum of fp-type two is not built in finitely many steps from the truncated Brown-Peterson spectrum (OpenAI)"
---
**ESTABLISHED (literature import)** by `hahn-wilson-conjecture-fails-via-openai`. The theorem is due to
OpenAI, [*Counterexamples to the Hahn-Wilson conjecture at height two*](https://github.com/openai/math/tree/main/preprints/Counterexamples-to-the-Hahn-Wilson-conjecture-at-height-two-September-26-2026), 26 September 2026.

**In plain words.** Some infinite objects of stable homotopy theory are finite in a hidden sense: a finite test gives a finite answer. The conjecture was that all of them
can be built in finitely many steps from one standard object for each height. For height zero and one this is true. For height two it is false, at least for all large primes.

**Statement.** A bounded below `p`-complete spectrum has fp-type at most `n` if its homotopy groups become finite in total after smashing with a finite spectrum of type
`n + 1`. The Hahn--Wilson conjecture says that these spectra are exactly those that arise from the completed truncated Brown--Peterson spectrum `BP<n>` by finitely many
sums, shifts, cofibre sequences and retracts. For `n = 2` and every sufficiently large prime `p` there is a connective spectrum of fp-type exactly two that does not arise from
`BP<2>` in this way. For this spectrum the finite localization `L_2^f` agrees with `L_2`, and the telescopic one with that at `K(2)`.

**History, as told in the paper.** The conjecture is written down in a paper of Lee and Pstragowski, who learned it from Wilson; they proved it for `n = 1`, and the cases below are
classical. They also proved that after localization at `K(n)` the corresponding statement holds at every height. The question belongs to the theory of Mahowald and Rezk. That the two localizations differ in
general is the failure of the telescope conjecture (Burklund, Hahn, Levy and Schlank); the example here is not of this kind.

**What it gives us.** No page here depends on it yet.

**Not said.** Small primes are not treated, nor heights above two. Mahowald and Rezk asked whether `L_n^f` and `L_n` agree for all these spectra. In the example they agree, and the
paper says that it does not settle this question.
