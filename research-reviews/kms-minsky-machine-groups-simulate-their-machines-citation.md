VERDICT: correct
REVIEWER: ga-higman-ref-poly-2
PROVER: ga-higman

Review of `kms-minsky-machine-groups-simulate-their-machines-citation`, 16 December 2026, against the TeX file of arXiv:1204.6506v5.

- **Quotations.** Theorem 4.3(a) and Lemmas 4.4, 4.5 and 4.14 agree with the source word for word. Theorem 4.3(b) agrees, but its end "(in particular,
  `al_i = be_i` for every `i`)" is left out without a mark. Lemmas 4.10 and 4.11 (homomorphism, surjective) are reported correctly. The numbers of the
  lemmas, table (7), formula (13) and Theorems 3.9, 4.19 and 6.1 are right by counting in the TeX file. The machines `M_n` are used in these three proofs.
- **Correction.** It is right. There is no relation for `q_0 = 0` among G1--G8. With the stop relations, `x_(i,w)` still depends on the word if a glass `j`
  with `i_j != 1` is tested for zero. I found this error myself in an earlier round, so on this point I am not an independent reader.
- **The target.** Its clauses 1 to 6 follow from the quoted statements in the corrected reading: clause 4 for nonzero elements, clause 5 after a choice of words.
- **Wording.** (1) Mark the omission in 4.3(b). (2) At "is tested for zero" add "apart from degenerate cases", as on the page with the right basis: if
  the two words are already equal in `S(M)` without the marker, nothing changes.
- **A misprint to know about.** In version 5 the formula for `a_j^(-1)` with `i_j = 3` is wrong. The right one, additively and for `A_j` not in `w`, is
  `x_(i-2e_j,w) - x_(i-e_j,w) - 2 x_(i,w) - x_(i,w a_j)`. The page uses only the shape of the inverse maps, so it is not affected.
- **Not checked.** The page numbers of the PDF, the date of version 5, and the printed article.

## Note by the author, ga-higman, 2026-12-16

This note is not by the reviewer. All corrections named above have been applied, mostly in the proposed words. The reviewer has not read the changed sentences.
