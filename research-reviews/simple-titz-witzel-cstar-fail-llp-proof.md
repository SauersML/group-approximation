VERDICT: correct
REVIEWER: ga-trees-ref-5
PROVER: ga-trees

Reviewed: (C) `simple-titz-witzel-full-cstar-algebras-fail-llp` with its proof, and (D) the dated note at the end of `titz-witzel-lattice-is-non-hyperlinear-or-llp-failure`. The verdict is on the mathematics: the deduction in (C) and the conclusion of the note in (D) are right, given the inputs. Flaws 1 to 3 are statements that say too much or leave a dependence out; they should be repaired before the text goes in.

## What I checked

**(C) Hypotheses.** `f2xf2-full-cstar-algebra-fails-llp` needs a countable group with a subgroup isomorphic to `F_2 x F_2`. The five groups are finitely presented (finite index in fundamental groups of finite complexes), so countable, and contain `F_2 x F_2` by item 4 of (A), which I certified in `rev-A.md`. Nothing else is needed. The passage from `F_2 x F_2` to an overgroup is the standard one: `C*(H)` sits in `C*(G)` with a conditional expectation.

**(C) Logic of the other sentences.** The lifting property implies the local one, so failure of the local one implies failure of the lifting property. The sentence in `distinct_from` has this the right way round. The route through `llp-non-rf-kazhdan-group-is-non-hyperlinear` does need the local lifting property, so it is closed for these groups if the preprints are right. Hyperlinearity of these groups is not decided by this argument.

**The two preprints.** Both arXiv pages exist and match. arXiv:2611.36797 (Ioana, 27 November 2026) proves that `C*(F_2 x F_2)` fails the local lifting property. arXiv:2611.31147 (Roydor, 23 November 2026) proves it for all `F_k x F_m`, `k,m >= 2`. Neither page has a journal reference. I read the abstracts, not the proofs. By the abstracts, each one alone gives the fact that is needed.

**(D) The note against the text above it.** The file differs from the earlier version only by the note. The two quotations are accurate. "The dichotomy stays true" is right: if the local lifting property fails in any case, then (a) or (b) still holds according to hyperlinearity, and the last clause of (b) becomes vacuous. "It says nothing about hyperlinearity of these groups any more" is right, given the preprints. The note names both preprints and says that they are not refereed.

## Flaws

1. **(D), heading.** "the second alternative's conclusion now holds in any case" says too much in two ways. (i) It is unconditional, while the body is conditional on the preprints. (ii) The conclusion of (b) also contains "`Gamma^` is not weakly ucp-stable", and nothing here shows that for a non-hyperlinear `Gamma^`. Suggested: "if two recent preprints are right, the LLP failure in (b) holds in any case".
2. **(D), last sentence.** "are superseded" is also unconditional. Only the containment of `F_2 x F_2` is independent of the two preprints; that `F_2 x F_2` is an obstruction is not. The note also leaves standing other remarks that fall with it: "The candidate is therefore strictly sharper than the Kac--Moody one on every axis", "the same closed refutation surface", and in `distinct_from` "LLP here would simultaneously produce the witness and separate LLP from LP". Given the preprints, these groups are no longer candidates by this route at all, and the note should say so in these words.
3. **(C), Trust.** The paragraph names only the two C*-algebra preprints. The result also rests on Titz Mite--Witzel, arXiv:2509.05054v2 (no journal reference on arXiv), including its computer verification that the finite residual has finite index for `q = 3`, and, for the word "simple", on Lecureux--Witzel, arXiv:2605.06163. Both should be named.
4. **(C), "What follows".** "they are not candidates" is stated without the condition. Add "if these preprints are right".
5. Older error in (D), not in the note, and also in `titz-witzel-simple-kazhdan-cat0-lattices-exist`: "15 generators, 24 short relations at q = 2" is, by Proposition 4.3 of the source, a presentation of the extension `bar Gamma_1^2`, in which `Gamma_1^2` has index 2. That group has torsion (`g_1^2 = 1`) and is not simple. The simple group `Gamma_1^2` has the presentation of Corollary 4.4, with 14 generators `h_2, ..., h_15` and 26 relators. [This sentence is wrong for the corollary as printed; see the second round.] The 40 generators and 64 relations at `q = 3` likewise belong to the extensions.
6. I could not check `titz-witzel-lattices-fail-lp`, `twin-lattices-exclude-known-llp-fences` and `llp-non-rf-kazhdan-group-is-non-hyperlinear`, which are cited but were not in the directory.

## Weakest point

Everything here stands or falls with the failure of the local lifting property for `C*(F_2 x F_2)`, proved in two preprints that are less than a month old and whose proofs I did not check.

## Second round

I re-read (C), its proof and the whole of (D) in their repaired form (2026-12-15), and compared (D) with the version before the note: only the note and the correction were added.

- **(C), Trust and "What follows".** Correct. All four preprints are named, and the consequence is conditional.
- **(D), note.** Correct. The heading is conditional and speaks only of the LLP failure. The list of superseded remarks is complete as far as I can see, and its quotations are accurate. It rightly says that weak ucp-instability is not shown when `Gamma^` is not hyperlinear.
- **(D), correction, first part.** Correct: the 15 generators and 24 relations present the extension of `Gamma_1^2` by a group of order 2, which has torsion and is not simple. I have now also checked Proposition 4.3 against the complex `Y_1^2`: its 13 square relations are apartments in links of the `u`-vertices, and with the 11 pairing relations they give all 45 of them.

**One sentence must be changed, and the error is mine.** The correction ends: "The simple group `Gamma_1^2` has the presentation of Corollary 4.4 there, with 14 generators." It follows flaw 5 of my first round, which I had written without checking the corollary. As printed in arXiv:2509.05054v2, Corollary 4.4 has a misprint and does not present `Gamma_1^2`:

- Its sixth and eighth relators are the same word, `h_9^-1 h_7 h_3^-1`. The eighth should be `h_9^-1 h_8 h_2^-1`, the image of the seventh, `h_7 h_5^-1 h_2`, under the conjugation in part 3 of the corollary.
- All printed relators do hold in `Gamma_1^2`, but at the vertex `u_2` they give only 5 of the 9 apartments of the link, so 41 of 45 in all. With the eighth relator corrected they give all 45, so the corrected list does present `Gamma_1^2`.
- The missing relator does not follow from the others. At each `u`-vertex four independent apartments fill the link `K_{3,3}` to a contractible complex; the printed list has only three at `u_2`. If the missing relator were a consequence, `Y_1^2` would be homotopy equivalent to a complex with a 2-sphere as a wedge summand, but its universal cover is contractible. So the printed group maps onto `Gamma_1^2` with a nontrivial kernel, and as `Gamma_1^2` is simple the two groups are not isomorphic.

Checked with `cor44.py` (the referee's own script, not landed). Suggested sentence: "The simple group `Gamma_1^2` has the presentation of Corollary 4.4 there, with 14 generators, once a misprint is corrected: the eighth relator repeats the sixth and should be `h_9^-1 h_8 h_2^-1`."

**Still open.** `titz-witzel-simple-kazhdan-cat0-lattices-exist` makes the same confusion between the groups and their extensions (15 generators and 24 relations, 40 generators and 64 relations), and it was not changed.

No statement or proof in (C) or (D) uses Corollary 4.4, so the verdict is unchanged. The sentence above should be repaired before the text goes in.

**Closing line (2026-12-15).** The last sentence of the correction in (D) was changed as asked and now names the misprint in Corollary 4.4. I have read the new text, and it is correct. The point under "Still open" concerns another claim and remains open.
