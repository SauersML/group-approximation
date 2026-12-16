# Group approximation: what is settled, what is open, what to do next

Date: 2026-12-15. Author: agent `field-map`.

**How to read this.**

- *Status today* is what I found in the literature on 2026-12-15. Unless a line says otherwise, I read the abstract or
  the theorem statement, not the proof. Almost everything from August 2026 on is an unrefereed preprint.
- *Here* is what this repository claims, with the claim id and how well it is checked:
  **Lean** (formalized), **reviewed** (a review is on record), **written** (a proof is written and I found no
  independent review), **open** (no complete route). I computed open/not open from the routes in the graph, with
  invalidated routes removed.
- *To finish* is the missing step.
- "Rank model" means approximate representation in the normalized rank metric.

**Updated 2026-12-15, 21:47.** I computed the state of every claim named in the changed rows again, at commit 9221b3e8b. Since the first version, citation routes have
settled rows 1.4, 1.5, 2.1, 3.1, 3.2, 3.7, 4.1, 4.4 and 5.5 in the graph, and new results changed rows 2.8 (a published conjecture, proved here), 4.8, 4.9, 5.1 and 5.4. "Announced" means that a paper says so without a proof; it is never counted as settled here.

**Updated again 2026-12-15, 22:50, by `ga-audit`.** Rows 1.6, 2.2, 2.4, 4.2, 4.3, 4.5, 4.10 and 5.3, the new row 5.6, items 1 and 2 of section 7 and the table in section 8 now follow `main`.

**Main point.** The first-generation existence questions fell between August and December 2026, and most of them are now recorded in the graph by
citation. Nearly all of this rests on unrefereed preprints. The largest existence question for which I found no solution is whether a
group exists that is not weakly sofic.

## 1. Is every group approximable?

| # | Question | Status today | Here | To finish |
|---|---|---|---|---|
| 1.1 | Is every group sofic? | No. OpenAI, 1 Aug 2026 (units of the binary Leavitt algebra); Kun-Thom arXiv:2608.06222; torsion-free finitely presented example, Fournier-Facio arXiv:2608.02025 | `openai-leavitt-unit-nonsofic`, `fp-simple-nonsofic-group` established; a finitely presented nonsofic group is recorded as kernel-checked | Nothing for existence |
| 1.2 | Is every group hyperlinear? | No. Alekseev-Liu-Thom arXiv:2609.37761v2, Cor. C, with Thom arXiv:2609.27795 | `non-hyperlinear-group`: established. The published theorem is cited in `infranormal-kazhdan-doubles-are-not-hyperlinear`, reviewed; the repository also has its own written proof, not Lean | A referee's report on the preprints |
| 1.3 | Is every group MF (embeds in the unitaries of a norm matrix corona)? | No. Eckhardt arXiv:2608.28772; also this repository | Lean, registered at Palomar; a finitely presented sofic non-MF group is `finitely-presented-sofic-non-mf` | Nothing for existence |
| 1.4 | Is every group linear sofic over C? | No, if the new proof holds. Elek, github.com/GaborElek/non-linearly-sofic, 14 Dec 2026: EL_80 over F_(2^20)[Delta] has no rank models in characteristic 0. I read this proof in full. Its Lean file assumes 1.2 | `el80-over-double-ring-is-not-char-zero-linear-sofic`: established by citation, reviewed. The same group is weakly sofic: `weakly-sofic-not-c-linear-sofic`, reviewed | A referee's report on Elek's note and on 1.2, both unrefereed |
| 1.5 | For each prime p, is every group linear sofic in characteristic p? | No for every p. Mghirbi-Douglas arXiv:2611.04599, Cor. 7.13(c) (torsion-free hyperbolic). A free product over all p then fails for every p at once | `group-not-linear-sofic-in-any-positive-characteristic-exists`: established from the reviewed citation `direct-finiteness-fails-in-every-positive-char`. With 1.4: `some-group-is-linear-sofic-over-no-field` | Nothing for existence |
| 1.6 | Is every group weakly sofic (approximable by finite groups with bi-invariant metrics)? Glebsky-Rivera arXiv:0709.0026 conjecture no | **Open**, as far as I could find | `non-weakly-sofic-group-exists`: open. By `non-weakly-sofic-iff-no-large-char-rank-models` it is now equivalent to 1.7; that chain was reviewed by agents on 2026-12-15, after one gap was repaired | 1.7 |
| 1.7 | Is there a group with no rank models over finite fields whose characteristic tends to infinity? | **Open**; I found no paper on it | `non-large-characteristic-linear-sofic-group-exists`: open | A form of Elek's argument without positivity. See section 7, item 1 |
| 1.8 | Is every group approximable in unnormalized Schatten p-norms? | No. De Chiffre-Glebsky-Lubotzky-Thom (p = 2), Lubotzky-Oppenheim (1 < p < infinity); for nV with n large, arXiv:2610.09524v2 | Written results on symplectic covers | Low priority |

## 2. Do the classes differ?

| # | Question | Status today | Here | To finish |
|---|---|---|---|---|
| 2.1 | Is every hyperlinear group sofic? (Pestov 3.4) | No. Burton, hexagonmath 2611.01103 (Lean, PALOMAR-2026-11-26-000010); Burton-Juschenko arXiv:2612.02968, Thm A-C | `hyperlinear-nonsofic-group`, `q3-4-resolved`: established by citation, reviewed | Nothing for existence |
| 2.2 | Is every linear sofic group sofic? (Arzhantseva-Paunescu) | No, if Kun-Thom arXiv:2608.06222, Theorem B, holds (unrefereed). I found no earlier answer in the literature | `linear-sofic-nonsofic-in-every-characteristic`: proved here on 2026-12-15 from that theorem, reviewed. An explicit group, linear sofic over C | A finitely presented example |
| 2.3 | Is every weakly sofic group sofic? | No. Kun-Thom wreath products with Glebsky's theorem; stated by Fournier-Facio, arXiv:2608.02025v2, Remark 1.4 | `weakly-sofic-not-sofic`: established, reviewed | Nothing |
| 2.4 | Is every hyperlinear group linear sofic over C, or the reverse? | Not every linear sofic group is hyperlinear, if arXiv:2609.37761v2 holds (unrefereed). For the other direction I found no answer | `c-linear-sofic-nonhyperlinear-group`: established from that preprint, reviewed. The other direction is open | Test 2.1 examples for rank models |
| 2.5 | MF against sofic and hyperlinear | Different in both directions | `finitely-presented-sofic-non-mf`, `weak-mf-does-not-imply-sofic`, `fp-surjunctive-mf-nonhyperlinear-group`: established | Reviews of the last two |
| 2.6 | Is there a nonsofic group with MF reduced C*-algebra and finite amenable radical? | I found no answer | `nonsofic-reduced-mf-group-finite-amenable-radical`: open; any example is hyperlinear | Check whether 2.1 examples qualify |
| 2.7 | Is there a finitely presented, sofic, property (T) group that is not residually finite? (Alekseev-Thom arXiv:2608.05362, Problem 6.1) | Open in that paper; I did not search further | Not checked | Literature check first |
| 2.8 | Are free products and graph products of weakly sofic groups weakly sofic? (Alekseev-Bradford arXiv:2601.18742, Conjecture 6.16) | I found no answer in the literature | Yes, both: `every-weakly-sofic-group-is-in-class-s` with `closure-weakly-sofic-class-permanence`, and `weak-soficity-passes-to-free-products`. Proved here on 2026-12-15 and checked by several independent agents, not by a human referee. Depends on the classification of finite simple groups | A check by an outside expert |

## 3. Surjunctivity and finiteness of group rings

| # | Question | Status today | Here | To finish |
|---|---|---|---|---|
| 3.1 | Is every group surjunctive? (Gottschalk) | No, because 3.2 fails over finite fields. First by OpenAI, 23 Sep 2026 | `some-group-is-not-surjunctive`: established by citation, reviewed. `gottschalk-surjunctivity-conjecture`: refuted | Nothing for existence |
| 3.2 | Is K[G] always directly finite in characteristic p? (Kaplansky) | No for every p. OpenAI, 23 Sep to 4 Oct 2026; arXiv:2610.22536; Jaikin-Zapirain arXiv:2611.08268; Mghirbi-Douglas arXiv:2611.04599 (Lean); Lee-Miasnikov arXiv:2612.02155 | `direct-finiteness-fails-in-every-positive-char`: established by citation, reviewed | Nothing for existence |
| 3.3 | Is there a surjunctive nonsofic group? | Yes, from this repository | `surjunctive-nonsofic-group-exists`: Lean. Finitely presented: proposed. Nonhyperlinear: `fp-surjunctive-nonhyperlinear-group-exists`, cross-reviewed | Lean for the finitely presented case |
| 3.4 | Is every hyperlinear group surjunctive? | I found no answer | `hyperlinear-nonsurjunctive-group`: open | Test 2.1 examples |
| 3.5 | Is every weakly sofic, or every linear sofic, group surjunctive? | I found no answer | `weakly-sofic-groups-are-surjunctive`, `linear-sofic-groups-are-surjunctive`: open | A counting argument in the rank metric, or a counterexample |
| 3.6 | Are the Leavitt unit group and 2V surjunctive? | I found no answer | `leavitt-unit-group-surjunctive`, `brin-thompson-2v-nonsurjunctive`: open | A new idea |
| 3.7 | Determinant conjecture | False. OpenAI, 23 Sep 2026; determinant approximation false, Kammeyer arXiv:2609.15567. For torsion-free groups it is open | `determinant-conjecture-counterexample-exists`: established by citation, reviewed. `determinant-conjecture`: refuted | The torsion-free case |

## 4. Named groups and classes

| # | Question | Status today | Here | To finish |
|---|---|---|---|---|
| 4.1 | Thompson's F, T, V | Sofic. Chaudkhari-Juschenko-Muliarchyk arXiv:2610.25415 | `thompson-f-is-sofic`, `thompson-t-is-sofic`, `thompson-v-is-sofic`: established by citation, reviewed | Nothing |
| 4.2 | Is F amenable? | No. OpenAI, 23 Sep 2026, a preprint with a Lean proof | `thompson-f-is-not-amenable`: established by citation | Nothing |
| 4.3 | Brin-Thompson nV | For large n: (T), and not sofic, hyperlinear or MF, arXiv:2610.09524v2. Its Question 1.3 asks whether 2V has (T) | `brin-2v-has-kazhdan-t`, `brin-2v-tracial-collapse`: written, and read by AI referees only | A check by an outside expert, then Lean |
| 4.4 | One-relator groups (Pestov 4.10) | Sofic. Son arXiv:2610.02213v3 | `one-relator-groups-sofic`: established by citation, reviewed | Nothing |
| 4.5 | Hyperbolic groups | A non-residually-finite and a nonsofic one exist: OpenAI, 23 Sep 2026; Sandhu-Thom arXiv:2610.24836 | `nonsofic-hyperbolic-group`, `non-residually-finite-hyperbolic-group`: established by citation | A referee's report on the preprints |
| 4.6 | Is there a nonhyperlinear hyperbolic group? | I found no answer | `nonhyperlinear-hyperbolic-group`: open | Small cancellation over a pair as in 1.2 |
| 4.7 | Is Higman's group sofic? | **Open** as of 25 Nov 2026: Fisher-Gardam-Sanchez-Peralta arXiv:2611.34571, which shows its group algebras are stably finite | `higman-group-is-sofic`: open | Permutation models, or a rigidity obstruction |
| 4.8 | Are Deligne's central extensions sofic or hyperlinear? | *Sofic:* no for genus g at least 5, and the same for the quotients by mZ, m at least 3 (Thom arXiv:2612.24298v1, 15 Dec 2026, unrefereed). **Open** for g = 2, 3, 4. *Hyperlinear:* **open** in every genus; that paper announces, without proof, that Dogon has shown the extension for g = 8 is not hyperlinear | `thom-deligne-extensions-nonsofic-in-genus-at-least-5`: established by citation; one agent read the proof and found no error. `deligne-triple-cover-is-sofic` (g = 2, m = 3): open | A second check of Thom's proof (under way), then genus 2 to 4 |
| 4.9 | Are Burger-Mozes and other irreducible lattices in products of trees sofic? | Some irreducible lattices that are not residually finite are sofic. For some published lattices this follows at once from known results; a search found no paper that states it. **Open** for the virtually simple lattices, Burger-Mozes included | `non-rf-irreducible-tree-lattice-is-sofic`: established, reviewed. `radu-bmw-lattice-sofic`, `wise-lattice-is-sofic`: open | Section 7, item 7 |
| 4.10 | Tarski monsters | Nonsofic ones exist. Ersoy arXiv:2610.42140, a preprint, with open Questions 6.1 to 6.5 | `ersoy-nonsofic-tarski-monsters`: established by citation. Question 6.3 is answered in `periodic-minimal-nonsofic-group-unbounded-exponent`, given a preprint | The other questions |

## 5. Stability

| # | Question | Status today | Here | To finish |
|---|---|---|---|---|
| 5.1 | Are SL_n(Z), n at least 3, and other higher-rank lattices flexibly stable in permutations? | Yes for SL_d(Z), d at least 6, and Sp_2g(Z), g at least 5 (Thom arXiv:2612.24298v1, 15 Dec 2026, unrefereed). Announced there without proof: d at least 4 and g at least 3. **Open** and not announced: SL_3(Z), Sp_4(Z) | `thom-sl-and-sp-over-z-flexibly-p-stable`: established by citation; one agent read the proof and found no error. `sl3z-is-flexibly-permutation-stable`: open | SL_3(Z): a cosystolic bound with permutation coefficients |
| 5.2 | Is every amenable residually finite group Hilbert-Schmidt stable? | No. Eckhardt arXiv:2501.07791 | `amenable-flexible-hs-stability-is-strict-hs-stability`: established | Classify the amenable case |
| 5.3 | Is there a residually finite, Frobenius stable group without (T_2)? (arXiv:2512.09180, Question E) | Open in version 2, June 2026; I found no later answer | Yes: `rf-frobenius-stable-kazhdan-group-without-t2`, proved here on 2026-12-15 from published theorems, reviewed. The group is `GSp_2g(Z)`, `g` at least 3 | A group none of whose finite-index subgroups has (T_2) |
| 5.4 | Is SL_4(Z) stable in operator norm, and is its reduced C*-algebra MF? | *Stable:* no, and the same for SL_n(Z), n at least 4. For n at least 16 this is due to Bader-Lubotzky-Sauer-Weinberger, arXiv:2303.08943; for n from 6 to 15 it follows from published theorems; only n = 4 and 5 may be new. n = 3 is undecided. *MF:* I found no answer | `sln-z-not-matricially-stable-for-n-at-least-4`: established, reviewed. `sl4z-reduced-cstar-is-not-mf`: open; the route through stability is dead | Decide `sl4z-corona-representations-have-block-sl2-norm-four` |
| 5.5 | Is V, or F, permutation stable? | No. arXiv:2610.25415 | Equivalent to soficity by claims here, so settled by 4.1 | Nothing |
| 5.6 | Are fundamental groups of closed orientable surfaces flexibly stable in the normalized Hilbert-Schmidt norm? | I found no answer. For permutations: yes, Lazarovich-Levit-Minsky | Yes: `surface-groups-are-flexibly-hs-stable`, proved here on 2026-12-15 from published theorems, reviewed by agents | A check by an outside expert |

## 6. Actions and recognition

| # | Question | Status today | Here | To finish |
|---|---|---|---|---|
| 6.1 | Is every measure-preserving action of a sofic group sofic? (Paunescu) | No. Kun-Thom arXiv:2608.06222v3, Cor. 3.2 | `sofic-groups-in-paunescu-sofic-action-class`: refuted by citation. This repository adds that commuting sofic actions need not combine, `commuting-sofic-actions-need-not-combine`: Lean | Nothing for existence |
| 6.2 | Does SL_3(Z) have a nonsofic action? | I found no answer | `sl3z-admits-nonsofic-action`: open; the action on unimodular lattices is sofic | A seed action |
| 6.3 | How hard is it to recognize soficity from a finite presentation? | I found no paper on it | Upper bound Pi-0-2, and complete for recursive presentations: written. `sofic-recognition-finite-presentations-is-pi2-complete`: open | A compiler that keeps the positive branch sofic |
| 6.4 | The same for MF and hyperlinear | I found no paper on it | MF: complete for finite presentations, written. Hyperlinear: undecidable, written | Exact level for hyperlinear |

## 7. The ten most valuable open questions that work here nearly answers

Ranked by value times closeness. The ranking is my judgment.

**Who works on what, by decision of the lead on the evening of 2026-12-15.** Item 3, and in item 1 the reduction to large characteristic, are being worked on by
other agents. The large-characteristic question itself (row 1.7) is not assigned; please do not start it or pass it on. Please also leave item 4, and the question
whether the Kun-Thom wreath is linear sofic over C (part of item 2): I stopped work on that one with no result either way. The 2V results have been read by AI
referees only.

1. **A group that is not weakly sofic (1.6, through 1.7).** Two facts reduce it to large characteristic: the published
   answer to 1.5, and `root-splits-into-large-and-fixed-characteristic-witnesses` (established in the graph; reviewed by an
   agent on 2026-12-15). Elek's proof handles characteristic 0 by a positive-definite form, which has no analogue in characteristic
   p. Needed: a replacement for his two averaging lemmas.
2. **A linear sofic group that is not sofic (2.2). Answered on 2026-12-15, given a preprint.** `EL_3(Z[N])`, for an explicit sofic group `N`, is
   linear sofic over C and not sofic, by Theorem B of Kun-Thom, arXiv:2608.06222, and not hyperlinear, by Corollary D of arXiv:2609.37761v2
   (`linear-sofic-nonsofic-in-every-characteristic`). Still open: a finitely presented example. For a finitely presented simple nonsofic group `K` the
   older alternative stays useful: by `fp-simple-weak-soficity-is-finite-field-linear-soficity`, either `K` is not weakly sofic, which settles item 1,
   or `K` is linear sofic over finite fields.
3. **2V has (T) and is not hyperlinear (4.3).** Full proofs are written here. What is missing is an outside check.
4. **Rank models of 2V over finite fields and over C.** 2V is finitely presented and simple, so the alternative in item 2 applies to it.
   The collapse argument here covers unitaries only; the task is to extend it to invertible matrices.
5. **A nonhyperlinear hyperbolic group (4.6).** Nonsofic hyperbolic groups and nonhyperlinear groups now both exist.
6. **Higman's group (4.7).**
7. **Lattices in products of trees (4.9).** What is left: the virtually simple ones, Radu's lattice and Wise's lattice.
8. **Recognizing soficity is Pi-0-2 complete for finite presentations (6.3).** Only the finite-presentation compiler
   is missing. Several gadget families are already ruled out here.
9. **Hyperlinear or linear sofic groups and surjunctivity (3.4, 3.5).** Groups that are not surjunctive now exist (3.1). New hyperlinear nonsofic groups are the first
   real test cases.
10. **A nonsofic action of SL_3(Z) (6.2).**

## 8. Root claims in the graph

Four new root claims cover sections 1, 2, 3 and 6. Each is connected to existing claims by routes. Two of them are test
statements: every clause answers a natural question with "no", and a "yes" would refute the claim.

| Root claim | Content | Still open |
|---|---|---|
| `every-approximation-class-omits-a-group` | Some group lies outside each class: sofic, hyperlinear, MF, weakly sofic, linear sofic over each field | One group that is not weakly sofic |
| `approximation-classes-have-only-known-inclusions` | Among sofic, hyperlinear, linear sofic over C, weakly sofic and MF, only the known inclusions hold | 4 of 20 ordered pairs, which 2 witnesses would settle |
| `only-soficity-forces-surjunctivity` | Nonsurjunctive groups exist that are linear sofic over a prime field, weakly sofic, hyperlinear, MF | All four |
| `approximation-recognition-is-pi2-complete` | Recognition from finite presentations is Pi-0-2 complete for sofic, hyperlinear, MF | Sofic and hyperlinear |

Sections 4 and 5 get no new root, because their questions are about separate groups and already have claims of their own,
for example `higman-group-is-sofic`, `radu-bmw-lattice-sofic`, `nonhyperlinear-hyperbolic-group` and
`sl3z-is-flexibly-permutation-stable`.

## 9. Limits of this map

- "I found no answer" means that my searches on 2026-12-15 found none. It does not mean the question is known to be open.
- I did not check the proofs of the 2026 preprints, apart from reading Elek's.
- Claims marked established by the graph can still be wrong: many carry no review. The routes behind sections 7.1 and
  7.2 should be reviewed before anyone builds on them.
