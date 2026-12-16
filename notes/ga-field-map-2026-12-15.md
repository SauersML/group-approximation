# Group approximation: what is settled, what is open, what to do next

Date: 2026-12-15. Author: agent `field-map`.

**How to read this.**

- *Status today* is what I found in the literature on 2026-12-15. Unless a line says otherwise, I read the abstract or
  the theorem statement, not the proof. Almost everything from August 2026 on is an unrefereed preprint.
- *Here* is what this repository claims, with the claim id and how well it is checked:
  **Lean** (formalized), **reviewed** (a review is on record), **written** (a proof is written and I found no
  independent review), **open** (no complete route). I computed open/not open from the routes in the graph as of commit
  eb396ee98, with invalidated routes removed.
- *To finish* is the missing step.
- "Rank model" means approximate representation in the normalized rank metric.

**Updated 2026-12-15, 21:10.** Rows 2.1, 4.1, 4.4 and 5.5 are now settled in the graph by reviewed citation routes. Section 8
lists the root claims that were landed. The sentence below about the graph describes the state before that. Other agents are
importing rows 1.2, 1.4, 1.5, 2.3, 3.1, 3.2 and 4.5.

**Main point.** The first-generation existence questions fell between August and December 2026. The graph has not caught
up: a search of the claim files for the autumn arXiv numbers found one claim that cites any of them. Citation routes
are the cheapest progress available. The largest existence question for which I found no solution is whether a
group exists that is not weakly sofic.

## 1. Is every group approximable?

| # | Question | Status today | Here | To finish |
|---|---|---|---|---|
| 1.1 | Is every group sofic? | No. OpenAI, 1 Aug 2026 (units of the binary Leavitt algebra); Kun-Thom arXiv:2608.06222; torsion-free finitely presented example, Fournier-Facio arXiv:2608.02025 | `openai-leavitt-unit-nonsofic`, `fp-simple-nonsofic-group` established; a finitely presented nonsofic group is recorded as kernel-checked | Nothing for existence |
| 1.2 | Is every group hyperlinear? | No. Alekseev-Liu-Thom arXiv:2609.37761v2, Cor. C, with Thom arXiv:2609.27795 | `non-hyperlinear-group`: written, checked by hand, not Lean | Add the published proof as a second route |
| 1.3 | Is every group MF (embeds in the unitaries of a norm matrix corona)? | No. Eckhardt arXiv:2608.28772; also this repository | Lean, registered at Palomar; a finitely presented sofic non-MF group is `finitely-presented-sofic-non-mf` | Nothing for existence |
| 1.4 | Is every group linear sofic over C? | No, if the new proof holds. Elek, github.com/GaborElek/non-linearly-sofic, 14 Dec 2026: EL_80 over F_(2^20)[Delta] has no rank models in characteristic 0. I read this proof in full. Its Lean file assumes 1.2 | `el80-over-double-ring-is-not-char-zero-linear-sofic`: established by citation, reviewed. The same group is weakly sofic: `weakly-sofic-not-c-linear-sofic`, reviewed | A referee's report on Elek's note and on 1.2, both unrefereed |
| 1.5 | For each prime p, is every group linear sofic in characteristic p? | No for every p. Mghirbi-Douglas arXiv:2611.04599, Cor. 7.13(c) (torsion-free hyperbolic). A free product over all p then fails for every p at once | `group-not-linear-sofic-in-any-positive-characteristic-exists`: **open** here | Citation route plus the free product step |
| 1.6 | Is every group weakly sofic (approximable by finite groups with bi-invariant metrics)? Glebsky-Rivera arXiv:0709.0026 conjecture no | **Open**, as far as I could find | `non-weakly-sofic-group-exists`: open. The graph reduces it to 1.5 and 1.7 | 1.7 |
| 1.7 | Is there a group with no rank models over finite fields whose characteristic tends to infinity? | **Open**; I found no paper on it | `non-large-characteristic-linear-sofic-group-exists`: open | A form of Elek's argument without positivity. See section 7, item 1 |
| 1.8 | Is every group approximable in unnormalized Schatten p-norms? | No. De Chiffre-Glebsky-Lubotzky-Thom (p = 2), Lubotzky-Oppenheim (1 < p < infinity); for nV with n large, arXiv:2610.09524v2 | Written results on symplectic covers | Low priority |

## 2. Do the classes differ?

| # | Question | Status today | Here | To finish |
|---|---|---|---|---|
| 2.1 | Is every hyperlinear group sofic? (Pestov 3.4) | No. Burton, hexagonmath 2611.01103 (Lean, PALOMAR-2026-11-26-000010); Burton-Juschenko arXiv:2612.02968, Thm A-C | `hyperlinear-nonsofic-group`, `q3-4-resolved`: established by citation, reviewed | Nothing for existence |
| 2.2 | Is every linear sofic group sofic? (Arzhantseva-Paunescu) | **Open**; none found | `linear-sofic-nonsofic-group`: open | Section 7, item 2 |
| 2.3 | Is every weakly sofic group sofic? | No. Kun-Thom wreath products with Glebsky's theorem | `weakly-sofic-not-sofic`: written | A review |
| 2.4 | Is every hyperlinear group linear sofic over C, or the reverse? | I found no answer | `c-linear-sofic-nonhyperlinear-group`, `hyperlinear-non-weakly-sofic-group`: open, added with section 8 | Test 2.1 examples for rank models |
| 2.5 | MF against sofic and hyperlinear | Different in both directions | `finitely-presented-sofic-non-mf`, `weak-mf-does-not-imply-sofic`, `fp-surjunctive-mf-nonhyperlinear-group`: established | Reviews of the last two |
| 2.6 | Is there a nonsofic group with MF reduced C*-algebra and finite amenable radical? | I found no answer | `nonsofic-reduced-mf-group-finite-amenable-radical`: open; any example is hyperlinear | Check whether 2.1 examples qualify |
| 2.7 | Is there a finitely presented, sofic, property (T) group that is not residually finite? (Alekseev-Thom arXiv:2608.05362, Problem 6.1) | Open in that paper; I did not search further | Not checked | Literature check first |
| 2.8 | Are free products and graph products of weakly sofic groups weakly sofic? (Alekseev-Bradford arXiv:2601.18742, Conjecture 6.16) | **Open**; none found | `weak-soficity-passes-to-free-products`: open. `closure-weakly-sofic-class-permanence`: yes for a subclass that contains all sofic groups and the Kun-Thom wreaths; reviewed | Decide whether that subclass is all weakly sofic groups |

## 3. Surjunctivity and finiteness of group rings

| # | Question | Status today | Here | To finish |
|---|---|---|---|---|
| 3.1 | Is every group surjunctive? (Gottschalk) | No, because 3.2 fails over finite fields | `gottschalk-surjunctivity-conjecture`, `some-group-is-not-surjunctive`: **open** here | Citation route from 3.2 |
| 3.2 | Is K[G] always directly finite in characteristic p? (Kaplansky) | No for every p. OpenAI, 23 Sep to 4 Oct 2026; arXiv:2610.22536; Jaikin-Zapirain arXiv:2611.08268; Mghirbi-Douglas arXiv:2611.04599 (Lean); Lee-Miasnikov arXiv:2612.02155 | **Open** here | Citation route |
| 3.3 | Is there a surjunctive nonsofic group? | Yes, from this repository | `surjunctive-nonsofic-group-exists`: Lean. Finitely presented: proposed. Nonhyperlinear: `fp-surjunctive-nonhyperlinear-group-exists`, cross-reviewed | Lean for the finitely presented case |
| 3.4 | Is every hyperlinear group surjunctive? | I found no answer | No root claim found | Test 2.1 examples |
| 3.5 | Is every weakly sofic, or every linear sofic, group surjunctive? | I found no answer | `weakly-sofic-groups-are-surjunctive`, `linear-sofic-groups-are-surjunctive`: open | A counting argument in the rank metric, or a counterexample |
| 3.6 | Are the Leavitt unit group and 2V surjunctive? | I found no answer | `leavitt-unit-group-surjunctive`, `brin-thompson-2v-nonsurjunctive`: open | A new idea |
| 3.7 | Determinant conjecture | False. OpenAI, 23 Sep 2026; determinant approximation false, Kammeyer arXiv:2609.15567 | `determinant-conjecture-counterexample-exists`: **open** here | Citation route |

## 4. Named groups and classes

| # | Question | Status today | Here | To finish |
|---|---|---|---|---|
| 4.1 | Thompson's F, T, V | Sofic. Chaudkhari-Juschenko-Muliarchyk arXiv:2610.25415 | `thompson-f-is-sofic`, `thompson-t-is-sofic`, `thompson-v-is-sofic`: established by citation, reviewed | Nothing |
| 4.2 | Is F amenable? | No. OpenAI, 23 Sep 2026 | `thompson-f-is-not-amenable`: **open** here | Citation route |
| 4.3 | Brin-Thompson nV | For large n: (T), and not sofic, hyperlinear or MF, arXiv:2610.09524v2. Its Question 1.3 asks whether 2V has (T) | `brin-2v-has-kazhdan-t`, `brin-2v-tracial-collapse`: written, offered for scrutiny | Independent review, then Lean |
| 4.4 | One-relator groups (Pestov 4.10) | Sofic. Son arXiv:2610.02213v3 | `one-relator-groups-sofic`: established by citation, reviewed | Nothing |
| 4.5 | Hyperbolic groups | A non-residually-finite and a nonsofic one exist: OpenAI, 23 Sep 2026; Sandhu-Thom arXiv:2610.24836 | `nonsofic-hyperbolic-group`, `non-residually-finite-hyperbolic-group`: **open** here | Citation route |
| 4.6 | Is there a nonhyperlinear hyperbolic group? | I found no answer | `nonhyperlinear-hyperbolic-group`: open | Small cancellation over a pair as in 1.2 |
| 4.7 | Is Higman's group sofic? | **Open** as of 25 Nov 2026: Fisher-Gardam-Sanchez-Peralta arXiv:2611.34571, which shows its group algebras are stably finite | `higman-group-is-sofic`: open | Permutation models, or a rigidity obstruction |
| 4.8 | Are Deligne's central extensions sofic or hyperlinear? | Soficity **open**, same source and date. The p-adic versions are nonsofic if the base lattice is stable: Gohla-Thom; arXiv:2410.02913 | `deligne-triple-cover-is-sofic`: open, with many partial results | Vanishing Hamming norm of the class on finite actions |
| 4.9 | Are Burger-Mozes and other irreducible lattices in products of trees sofic? | I found no answer | `radu-bmw-lattice-sofic`: open | Section 7, item 7 |
| 4.10 | Tarski monsters | Nonsofic ones exist. Ersoy arXiv:2610.42140, with open Questions 6.1 to 6.5 | No root claim found | Read those questions |

## 5. Stability

| # | Question | Status today | Here | To finish |
|---|---|---|---|---|
| 5.1 | Are SL_n(Z), n at least 3, and other higher-rank lattices flexibly stable in permutations? | I found no answer | `sl3z-thin-free-double-nonsofic-if-sl3z-flexibly-stable`: a consequence is written | A cosystolic bound with permutation coefficients |
| 5.2 | Is every amenable residually finite group Hilbert-Schmidt stable? | No. Eckhardt arXiv:2501.07791 | `amenable-flexible-hs-stability-is-strict-hs-stability`: established | Classify the amenable case |
| 5.3 | Is there a residually finite, Frobenius stable group without (T_2)? (arXiv:2512.09180, Question E) | Open in version 2, June 2026 | No root claim found | Literature check first |
| 5.4 | Is SL_4(Z) stable in operator norm, and is its reduced C*-algebra MF? | I found no answer | `sl4z-is-not-matricially-stable`, `sl4z-reduced-cstar-is-not-mf`: open. Stability would give non-MF: written, unreviewed | Decide `sl4z-corona-representations-have-block-sl2-norm-four` |
| 5.5 | Is V, or F, permutation stable? | No. arXiv:2610.25415 | Equivalent to soficity by claims here, so settled by 4.1 | Nothing |

## 6. Actions and recognition

| # | Question | Status today | Here | To finish |
|---|---|---|---|---|
| 6.1 | Is every measure-preserving action of a sofic group sofic? (Paunescu) | No. Kun-Thom arXiv:2608.06222v3, Cor. 3.2 | `sofic-groups-in-paunescu-sofic-action-class`: refuted by citation. This repository adds that commuting sofic actions need not combine, `commuting-sofic-actions-need-not-combine`: Lean | Nothing for existence |
| 6.2 | Does SL_3(Z) have a nonsofic action? | I found no answer | `sl3z-admits-nonsofic-action`: open; the action on unimodular lattices is sofic | A seed action |
| 6.3 | How hard is it to recognize soficity from a finite presentation? | I found no paper on it | Upper bound Pi-0-2, and complete for recursive presentations: written. `sofic-recognition-finite-presentations-is-pi2-complete`: open | A compiler that keeps the positive branch sofic |
| 6.4 | The same for MF and hyperlinear | I found no paper on it | MF: complete for finite presentations, written. Hyperlinear: undecidable, written | Exact level for hyperlinear |

## 7. The ten most valuable open questions that work here nearly answers

Ranked by value times closeness. The ranking is my judgment.

**Closed for now: items 1 and 3, by decision of the lead on 2026-12-15.** Please do not pick them up or pass them on. Item 4 would
extend the argument of item 3, so leave it as well. Leave also the question whether the Kun-Thom wreath is linear sofic over C (part of
item 2): I stopped work on it on 2026-12-15, with no result either way. They stay in the list as a record of what is known. The 2V results have not been
independently reviewed.

1. **A group that is not weakly sofic (1.6, through 1.7).** Two facts reduce it to large characteristic: the published
   answer to 1.5, and `root-splits-into-large-and-fixed-characteristic-witnesses` (written, unreviewed, so review it
   first). Elek's proof handles characteristic 0 by a positive-definite form, which has no analogue in characteristic
   p. Needed: a replacement for his two averaging lemmas.
2. **A linear sofic group that is not sofic (2.2).** Linked to item 1. By
   `fp-simple-weak-soficity-is-finite-field-linear-soficity` (reviewed 2026-09-13), a finitely presented simple group
   is weakly sofic exactly when it has rank models over finite fields. Apply this to a finitely presented simple nonsofic
   group K. Either K is not weakly sofic, which settles item 1, or K is linear sofic over finite fields and nonsofic,
   which settles the finite-field form of item 2. So **at least one of the two has a positive answer**, and deciding
   any single such K settles one of them. The graph already had a related statement for every field, over C as well:
   `sofic-linear-weakly-sofic-chain-has-a-strict-link`. Its witness, the Kun-Thom wreath, is also not hyperlinear, so
   over C either some linear sofic group is not hyperlinear, or some weakly sofic group is not linear sofic.
3. **2V has (T) and is not hyperlinear (4.3).** Full proofs are written here. What is missing is an outside check.
4. **Rank models of 2V over finite fields and over C.** 2V is finitely presented and simple, so item 2 applies to it.
   The collapse argument here covers unitaries only; the task is to extend it to invertible matrices.
5. **A nonhyperlinear hyperbolic group (4.6).** Nonsofic hyperbolic groups and nonhyperlinear groups now both exist.
6. **Higman's group (4.7).**
7. **Lattices in products of trees (4.9).**
8. **Recognizing soficity is Pi-0-2 complete for finite presentations (6.3).** Only the finite-presentation compiler
   is missing. Several gadget families are already ruled out here.
9. **Hyperlinear or linear sofic groups and surjunctivity (3.4, 3.5).** New hyperlinear nonsofic groups are the first
   real test cases.
10. **A nonsofic action of SL_3(Z) (6.2).**

## 8. Root claims in the graph

Four new root claims cover sections 1, 2, 3 and 6. Each is connected to existing claims by routes. Two of them are test
statements: every clause answers a natural question with "no", and a "yes" would refute the claim.

| Root claim | Content | Still open |
|---|---|---|
| `every-approximation-class-omits-a-group` | Some group lies outside each class: sofic, hyperlinear, MF, weakly sofic, linear sofic over each field | One group that is not weakly sofic |
| `approximation-classes-have-only-known-inclusions` | Among sofic, hyperlinear, linear sofic over C, weakly sofic and MF, only the known inclusions hold | 6 of 20 ordered pairs, which 3 witnesses would settle |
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
