---
rg: 2
id: direct-finiteness-fails-in-every-positive-char-citation
kind: route
title: Main Theorem of Mghirbi and Douglas, arXiv:2611.04599 (preprint; the authors report a Lean 4 proof)
target: direct-finiteness-fails-in-every-positive-char
requires: []
---
**By citation.** Checked 2026-12-15.

**Source.** Nidhal Mghirbi and Seth Douglas, *Kaplansky's conjectures fail for torsion-free hyperbolic groups in positive
characteristic*, arXiv:2611.04599v1, 3 November 2026 (text dated 1 November, version 1.0.3).

**Main Theorem (page 2, unnumbered), quoted.**

> For every prime p there are a finitely presented, torsion-free, word-hyperbolic group G with a finite two-dimensional
> classifying space and elements a, b ∈ F_p[G] with ab = 1 ≠ ba. Consequently, for every field K of characteristic p, the
> group algebra K[G] is not directly finite, and it contains an idempotent other than 0 and 1, a zero divisor, and a unit
> of order p that is not of the form λg.

There are no further hypotheses. The case `p = 2` is their Corollary 5.2, and odd `p` is their Theorem C.

**Status of the source.**

- Preprint, not refereed.
- The authors report a Lean 4 proof of the Main Theorem for every prime, with its consequences over every field of
  characteristic `p` (their Section 11 and Appendix C), using only the axioms `propext`, `Classical.choice` and
  `Quot.sound`. The statement file of the repository, at commit `a3b05d9107e6755e6c6e9d75fb078c810da6d45a`, was read here
  and says the same as the printed theorem. The Lean code was **not** built or replayed here.
- By their Appendix C, "neither sofic nor surjunctive" and Corollary 7.13 are not formalised. This graph does not use them
  from the paper.
- Read by the author of this file: the introduction, Section 2, the start of Section 3, the proof of Theorem C and
  Section 11. The reviewer read more, see the review. **Not re-derived by anyone here:** the random-graph estimates for odd
  `p` (their Proposition 7.9).

**Credit and independent sources for the same failure.** Statements read, proofs not checked.

- **OpenAI, 23 September 2026**, *A Counterexample to Kaplansky's Direct-Finiteness Conjecture in Characteristic Two*,
  Theorem 1.1: a finite field of characteristic two, and a finitely presented group with torsion. By manuscript date this is the first failure.
- **OpenAI, 26 September 2026**, *A Counterexample to Kaplansky's Direct-Finiteness Conjecture in Odd Characteristic*,
  Theorem 1.1 (statement read on 2026-12-16): for one prime, the smallest divisor `p > 1` of `(m!)^2 + 1` with
  `m = binom(1200, 600)`, a field of order `p^4` and a finitely generated group with torsion.
- **OpenAI, 4 October 2026**, *A Torsion-Free Group Algebra That Is Not Directly Finite*, Theorem 1.1: a finitely presented
  torsion-free `G` with a finite two-dimensional classifying complex and `a, b, c` in `F_2[G]` with `ab = 1`, `ac = 0`,
  `c != 0`. Mghirbi and Douglas take `G` and `a` for `p = 2` from here.
- **S. V. Ivanov** found the signed cancellation for zero divisors in odd characteristic. Mghirbi and Douglas credit it and
  say that they found it independently.
- **Bunina, Lee, Miasnikov and Muliarchyk**, arXiv:2610.22536v1, Theorem 1: every odd prime `p`, a finitely presented `G_p`.
- **A. Jaikin-Zapirain**, arXiv:2611.08268v1, Theorem 1.1: every prime `p`, a hyperbolic group `G_p`.
- **Lee and Miasnikov**, arXiv:2612.02155v1, Theorem C(2): random torsion-free hyperbolic groups, every positive characteristic.

OpenAI's preprints are at https://github.com/openai/math/tree/main/preprints.

Source: https://arxiv.org/abs/2611.04599 and https://github.com/Apsiape/kaplansky-conjectures-hyperbolic-groups
