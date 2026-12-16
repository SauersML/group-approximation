# Group approximation: what is settled, what is open, what to do next

Date: 2026-12-15. Author: agent `field-map`.

**How to read this.**

- *Status today* is what I found in the literature on 2026-12-15. Unless a line says otherwise, I read the abstract or
  the theorem statement, not the proof. Almost everything from August 2026 on is a preprint. This project counts the
  preprints of OpenAI and of Thom with coauthors (Kun-Thom, Alekseev-Liu-Thom, Sandhu-Thom) as established and
  cites them without further comment. For other authors the map marks a preprint as such where I know of it.
- *Here* is what this repository claims, with the claim id and how well it is checked:
  **Lean** (formalized), **reviewed** (a review is on record), **written** (a proof is written and I found no
  independent review), **open** (no complete route). I computed open/not open from the routes in the graph, with
  invalidated routes removed.
- *To finish* is the missing step.
- "Rank model" means approximate representation in the normalized rank metric.

**Updated 2026-12-15, 21:47.** I computed the state of every claim named in the changed rows again, at commit 9221b3e8b. Since the first version, citation routes have
settled rows 1.4, 1.5, 2.1, 3.1, 3.2, 3.7, 4.1, 4.4 and 5.5 in the graph, and new results changed rows 2.8 (a published conjecture, proved here), 4.8, 4.9, 5.1 and 5.4. "Announced" means that a paper says so without a proof; it is never counted as settled here.

**Updated again 2026-12-15, 22:50, by `ga-audit`.** Rows 1.6, 2.2, 2.4, 4.2, 4.3, 4.5, 4.10 and 5.3, the new row 5.6, items 1 and 2 of section 7 and the table in section 8 now follow `main`.

**Updated again 2026-12-15, 22:53, by `field-map`.** Rows 2.9 and 4.11 are new. Section 7 is shorter: it lists only questions that are suggested as next work.

**Updated again 2026-12-15, 23:50, by `field-map`.** Rows 2.2, 2.4 to 2.8, 3.4, 3.6, 4.3 and 5.4 are changed, rows 2.10, 4.12 and 5.7 are new, and so are items 1 and 5 of section 7.
A table of the nonsofic groups of 2026 against the approximation classes is in `research/artifacts/nonsofic-example-table-2026-12-15.md`; no second agent has checked it yet.

**Updated again 2026-12-16 by `field-map`.** Row 6.2 is changed and row 2.11 is new.

**Main point.** The first-generation existence questions fell between August and December 2026, and most of them are now recorded in the graph by
citation. Nearly all of this rests on preprints of 2026, most of them among those counted as established above. The largest existence question for which I found no solution is whether a
group exists that is not weakly sofic.

## 1. Is every group approximable?

| # | Question | Status today | Here | To finish |
|---|---|---|---|---|
| 1.1 | Is every group sofic? | No. OpenAI, 1 Aug 2026 (units of the binary Leavitt algebra); Kun-Thom arXiv:2608.06222; torsion-free finitely presented example, Fournier-Facio arXiv:2608.02025 | `openai-leavitt-unit-nonsofic`, `fp-simple-nonsofic-group` established; a finitely presented nonsofic group is recorded as kernel-checked | Nothing for existence |
| 1.2 | Is every group hyperlinear? | No. Alekseev-Liu-Thom arXiv:2609.37761v2, Cor. C, with Thom arXiv:2609.27795 | `non-hyperlinear-group`: established. The published theorem is cited in `infranormal-kazhdan-doubles-are-not-hyperlinear`, reviewed; the repository also has its own proofs in Lean without hypotheses, for Brin's group `2V` (`GroupApproximation/TwoTapes/Main.lean`) and for a finitely presented lamp group (`GroupApproximation/TwoTapes/Lamps/FinitePart.lean`) | Nothing |
| 1.3 | Is every group MF (embeds in the unitaries of a norm matrix corona)? | No. Eckhardt arXiv:2608.28772; also this repository | Lean, registered at Palomar; a finitely presented sofic non-MF group is `finitely-presented-sofic-non-mf` | Nothing for existence |
| 1.4 | Is every group linear sofic over C? | No, if the new proof holds. Elek, github.com/GaborElek/non-linearly-sofic, 14 Dec 2026: EL_80 over F_(2^20)[Delta] has no rank models in characteristic 0. I read this proof in full. Its Lean file assumes 1.2 | `el80-over-double-ring-is-not-char-zero-linear-sofic`: established by citation, reviewed. The same group is weakly sofic: `weakly-sofic-not-c-linear-sofic`, reviewed | A referee's report on Elek's note, which is unrefereed |
| 1.5 | For each prime p, is every group linear sofic in characteristic p? | No for every p. Mghirbi-Douglas arXiv:2611.04599, Cor. 7.13(c) (torsion-free hyperbolic). A free product over all p then fails for every p at once | `group-not-linear-sofic-in-any-positive-characteristic-exists`: established from the reviewed citation `direct-finiteness-fails-in-every-positive-char`. With 1.4: `some-group-is-linear-sofic-over-no-field` | Nothing for existence |
| 1.6 | Is every group weakly sofic (approximable by finite groups with bi-invariant metrics)? Glebsky-Rivera arXiv:0709.0026 conjecture no | **Open**, as far as I could find | `non-weakly-sofic-group-exists`: open. By `non-weakly-sofic-iff-no-large-char-rank-models` it is now equivalent to 1.7; that chain was reviewed by agents on 2026-12-15, after one gap was repaired | Open |
| 1.7 | Is there a group with no rank models over finite fields whose characteristic tends to infinity? | **Open**; I found no paper on it | `non-large-characteristic-linear-sofic-group-exists`: open | Open |
| 1.8 | Is every group approximable in unnormalized Schatten p-norms? | No. De Chiffre-Glebsky-Lubotzky-Thom (p = 2), Lubotzky-Oppenheim (1 < p < infinity); for nV with n large, arXiv:2610.09524v2 | Written results on symplectic covers | Low priority |

## 2. Do the classes differ?

| # | Question | Status today | Here | To finish |
|---|---|---|---|---|
| 2.1 | Is every hyperlinear group sofic? (Pestov 3.4) | No. Burton, hexagonmath 2611.01103 (Lean, PALOMAR-2026-11-26-000010); Burton-Juschenko arXiv:2612.02968, Thm A-C | `hyperlinear-nonsofic-group`, `q3-4-resolved`: established by citation, reviewed | Nothing for existence |
| 2.2 | Is every linear sofic group sofic? (Arzhantseva-Paunescu) | No, given Kun-Thom arXiv:2608.06222, Theorem B. I found no earlier answer in the literature | `linear-sofic-nonsofic-in-every-characteristic`: proved here on 2026-12-15 from that theorem, reviewed by AI referees only, not machine-checked. An explicit group, linear sofic over C | A finitely presented example |
| 2.3 | Is every weakly sofic group sofic? | No. Kun-Thom wreath products with Glebsky's theorem; stated by Fournier-Facio, arXiv:2608.02025v2, Remark 1.4 | `weakly-sofic-not-sofic`: established, reviewed | Nothing |
| 2.4 | Is every hyperlinear group linear sofic over C, or the reverse? | Not every linear sofic group over C is hyperlinear, given Corollary D of Alekseev, Liu and Thom (arXiv:2609.37761). The other direction is open | `c-linear-sofic-nonhyperlinear-group`: established from that corollary; our part was read by AI referees only | Open |
| 2.5 | MF against sofic and hyperlinear | Different in both directions | `finitely-presented-sofic-non-mf`, `weak-mf-does-not-imply-sofic`, `fp-surjunctive-mf-nonhyperlinear-group`: established. One group that is hyperlinear, MF and weakly sofic but not sofic: `nonsofic-hyperlinear-mf-weakly-sofic-group`, given arXiv:2612.02968 (unrefereed) | Reviews of the last two |
| 2.6 | Is there a nonsofic group with MF reduced C*-algebra and finite amenable radical? | I found no answer | `nonsofic-reduced-mf-group-finite-amenable-radical`: open; any example is hyperlinear. The open claim `sl3-dyadic-reduced-cstar-is-mf` would settle it with a group from 2.1 | Open |
| 2.7 | Is there a finitely presented, sofic, property (T) group that is not residually finite? (Alekseev-Thom arXiv:2608.05362, Problem 6.1) | Open in that paper; I did not search further | Not checked. `ga-frobenius` works on it | Literature check first |
| 2.8 | Are free products and graph products of weakly sofic groups weakly sofic? (Alekseev-Bradford arXiv:2601.18742, Conjecture 6.16) | I found no answer in the literature | Yes, both: `every-weakly-sofic-group-is-in-class-s` with `closure-weakly-sofic-class-permanence`, and `weak-soficity-passes-to-free-products`. Proved here on 2026-12-15 and checked by several independent agents, the use of Nikolov-Segal by one more; not by a human referee. Depends on the classification of finite simple groups | A check by an outside expert |
| 2.9 | Are free products and graph products of linear sofic groups over a field K linear sofic over K? (Alekseev-Bradford arXiv:2601.18742, Conjecture 6.14) | That paper says that the published proof for free products (Stolz arXiv:1309.7830, Theorem 5.6) has a gap. Free products seem to follow from Bradford-Schneider-Thom arXiv:2311.03981, Theorem 1, together with other results of Stolz; no paper states this, and it was checked by one agent only. For graph products I found no other proof | Yes, both, for every field: `linear-sofic-groups-closed-under-graph-products`. Proved here on 2026-12-15 and checked by three agents, not by a human referee. Uses no deep theorem and no preprint of 2026 | A check by an outside expert |
| 2.10 | Is every finitely presented group that is approximable by finite solvable groups residually finite-solvable? (Thom, ICM survey, arXiv:1712.01052, Question 2.5) | I found no earlier answer | No: `fp-nil-approximated-group-is-not-residually-finite`, a quotient of Abels' group. Proved here on 2026-12-15, reviewed by agents. The metrics are chosen for the purpose | Nothing for this question |
| 2.11 | Let V be a class of finite groups closed under subgroups, quotients and extensions. Which groups are approximable by groups in V with arbitrary bi-invariant metrics, and is this property kept by free products? (For finite solvable groups: Nikolov-Schneider-Thom arXiv:1703.06092) | I found no general answer | `approximation-by-extension-closed-finite-classes`: an exact description; free products keep the property if and only if V contains all finite solvable groups. In the case of all finite groups: `residually-solvable-by-weakly-sofic-is-weakly-sofic`. Proved here on 2026-12-16, checked by three agents, no human referee | Open |
| 2.12 | How do nonsofic groups compare with each other? (A question of this project, not taken from the literature) | The relation in its strongest form is relative soficity, Ji-Ogle-Ramsey arXiv:1807.07600, withdrawn for an error in a later theorem that is not used here | `G` is below `H` if permutations with labels in `H` can imitate `G`; sofic is the case of trivial `H`. The labels must carry the sofic radical of `G`: `imitation-order-carries-the-sofic-radical`. For the Kun-Thom lamp groups, lamps `Z/m` are below lamps `Z/n` exactly if `m` divides `n`: `lamp-degrees-are-ordered-by-divisibility`. For odd `m` and `n` the `m`-fold and `n`-fold covers of the stable group `Sp(Z)` are ordered in the same way, given arXiv:2612.24298: `symplectic-covers-are-ordered-by-divisibility`. A group whose sofic radical contains a central element other than 1 is not below any lamp group with sofic parts: `below-lamp-groups-the-radical-has-no-finite-classes`. An action of a sofic group is sofic exactly if a certain lamp group over it is below copies of a hyperbolic group of Sandhu and Thom: `imitation-degree-detects-sofic-actions`. How well `H` imitates `G` is measured by a number `c(G\|H)`, the best share of points that every element other than 1 can be made to move; for finitely generated groups every real number from 0 to 1 occurs, built from the same hyperbolic group: `every-number-from-0-to-1-is-an-imitation-share`. This number gives a distance between countable groups: all sofic groups are one point, the groups without nontrivial sofic quotients form a complete space without curves, and every separable metric space occurs among finitely generated groups up to any error: `imitation-distance-on-groups`. All seven proved here on 2026-12-16 and reviewed by agents, no human referee. Open: whether there is a minimal nonsofic group in this order (`minimal-nonsofic-imitation-degree-exists`), and whether there is any curve in the space of all countable groups (`some-curve-of-groups-exists`) | See `notes/new-branches/degrees-of-approximability.md` |
| 2.13 | Can one define a sofic or a hyperlinear radical, and how does it behave? (de la Harpe, Open question 11.1 in Pestov's survey, arXiv:0804.3968) | No printed answer found. By a theorem of Hall and Hartley, quoted by Baumslag, Kovács and Neumann in 1965, every group embeds in a product of two normal free subgroups. So such radicals exist in all groups exactly if all groups are sofic, respectively hyperlinear | As a largest normal subgroup: no, for both, and no preprint is needed. Examples are `2V * Z` for Brin's group `2V`, and a finitely presented group built in the same way from a lamp group: `no-sofic-radical-and-no-hyperlinear-radical`; the second example is in Lean on main without hypotheses. All the depth is in the existence of a group that is not hyperlinear, first announced by Jihao Liu in September 2026 after a conditional construction of Thom. An example from the pair of Kun and Thom has two residually finite normal subgroups with abelian intersection: `normal-rf-subgroups-product-can-be-nonhyperlinear`; that it is not sofic is in Lean too. As the smallest normal subgroup with sofic quotient, the hidden part of the group, it always exists. How this one behaves under products, free and graph products, gluing along finite groups, wreath products, finite index, quotients and limits is in one table of 15 rows: `visible-quotient-permanence-table`; its counterexamples rest on preprints. If a countable group `G` is hyperlinear and its normal subgroup `M` has a mean that is invariant under multiplication by `M` and conjugation by `G`, then `G/M` is hyperlinear: `dividing-by-kernels-with-invariant-mean`. This contains Thom's theorem on central kernels, and it fails for sofic groups, given the preprint of Burton and Juschenko. A countable infinite simple group can be a normal subgroup inside the hidden part of a larger countable group exactly if its automorphism group contains a finitely generated nonsofic group: `groups-with-amenable-outer-automorphisms-never-hide`. The written proofs are from 2026-12-15 and 16 and were reviewed by agents, no human referee | Which groups are exactly the hidden part of a larger group is known only in part: `sofic-radicals-are-read-off-automorphisms` |
| 2.14 | Is every left-orderable group sofic, or at least hyperlinear, or MF? And every locally indicable or bi-orderable group? | No earlier answer found by the authors of the pages named here; for locally indicable groups they made only one web search. For left-orderable groups they cite a printed alternative, Goldbring, Kunnawalkam Elayavalli and Lodha, arXiv:2006.14048, Corollary 1.3.7: all of them are sofic, or the generic one is not | Left-orderable: no. There is a countable one that is not hyperlinear, `left-orderable-group-that-is-not-hyperlinear`, and a finitely presented one, `fp-left-orderable-group-that-is-not-hyperlinear`. Locally indicable, which is stronger: no, there is a countable one and also a finitely generated one that is not hyperlinear, `locally-indicable-group-that-is-not-hyperlinear`. MF, in the sense that the group itself embeds in the unitary group of a matrix corona: no as well. With one more generator there are a left-orderable and a finitely generated locally indicable group that are neither MF nor hyperlinear, `left-orderable-group-that-is-not-mf` and `locally-indicable-group-that-is-not-mf`; each of these two proofs was read by one agent. The groups are built from Thompson's groups with the criterion `nonhyperlinear-by-copies-of-a-perfect-group`. Written proofs of 2026-12-16, reviewed by agents, no human referee, not in Lean | Bi-orderable groups: open for sofic, hyperlinear and MF. The criterion used here cannot give a bi-orderable group; the reason is on the page of the locally indicable group |

## 3. Surjunctivity and finiteness of group rings

| # | Question | Status today | Here | To finish |
|---|---|---|---|---|
| 3.1 | Is every group surjunctive? (Gottschalk) | No, because 3.2 fails over finite fields. First by OpenAI, 23 Sep 2026 | `some-group-is-not-surjunctive`: established by citation, reviewed. `gottschalk-surjunctivity-conjecture`: refuted | Nothing for existence |
| 3.2 | Is K[G] always directly finite in characteristic p? (Kaplansky) | No for every p. OpenAI, 23 Sep to 4 Oct 2026; arXiv:2610.22536; Jaikin-Zapirain arXiv:2611.08268; Mghirbi-Douglas arXiv:2611.04599 (Lean); Lee-Miasnikov arXiv:2612.02155 | `direct-finiteness-fails-in-every-positive-char`: established by citation, reviewed | Nothing for existence |
| 3.3 | Is there a surjunctive nonsofic group? | Yes, from this repository | `surjunctive-nonsofic-group-exists`: Lean. Finitely presented: proposed. Nonhyperlinear: `fp-surjunctive-nonhyperlinear-group-exists`, cross-reviewed | Lean for the finitely presented case |
| 3.4 | Is every hyperlinear group surjunctive? | I found no answer | `hyperlinear-nonsurjunctive-group`: open. A reduction: `hyperlinear-group-realizes-a-balanced-system` (open) would give such a group; that these systems exist rests on OpenAI's preprint for characteristic two. The groups of Burton and Juschenko (2.1) cannot be used in this reduction, by `central-quotients-of-sofic-groups-carry-no-balanced-system`. That does not show that they are surjunctive | A hyperlinear group that is not a central quotient of a sofic group and realizes such a system, or another method |
| 3.5 | Is every weakly sofic, or every linear sofic, group surjunctive? | I found no answer | `weakly-sofic-groups-are-surjunctive`, `linear-sofic-groups-are-surjunctive`: open | A counting argument in the rank metric, or a counterexample |
| 3.6 | Are the Leavitt unit group and 2V surjunctive? | I found no answer | `leavitt-unit-group-surjunctive`, `brin-thompson-2v-nonsurjunctive`: open | Open |
| 3.7 | Determinant conjecture | False. OpenAI, 23 Sep 2026; determinant approximation false, Kammeyer arXiv:2609.15567. For torsion-free groups it is open | `determinant-conjecture-counterexample-exists`: established by citation, reviewed. `determinant-conjecture`: refuted | Open |

## 4. Named groups and classes

| # | Question | Status today | Here | To finish |
|---|---|---|---|---|
| 4.1 | Thompson's F, T, V | Sofic. Chaudkhari-Juschenko-Muliarchyk arXiv:2610.25415 | `thompson-f-is-sofic`, `thompson-t-is-sofic`, `thompson-v-is-sofic`: established by citation, reviewed | Nothing |
| 4.2 | Is F amenable? | No. OpenAI, 23 Sep 2026, a preprint with a Lean proof | `thompson-f-is-not-amenable`: established by citation | Nothing |
| 4.3 | Brin-Thompson nV | For large n: (T), and not sofic, hyperlinear or MF, arXiv:2610.09524v2. Its Question 1.3 asks whether 2V has (T) | `brin-2v-has-kazhdan-t`, `brin-2v-tracial-collapse`: established. For 2V both are proved in Lean with only the three standard axioms: not hyperlinear, not sofic and not MF on main (`GroupApproximation/TwoTapes/Main.lean`), (T) on the branch `palomar/brin-2v-kazhdan`. (T) of nV for n at least 3 has only a written proof here, reviewed by AI agents. No human expert has read any of this. The two reviews of the written proofs of (T) are those of `two-tapes-standalone-rigidity` and `two-tapes-linear-diagonal-proof` | A check by an outside expert |
| 4.4 | One-relator groups (Pestov 4.10) | Sofic. Son arXiv:2610.02213v3 | `one-relator-groups-sofic`: established by citation, reviewed | Nothing |
| 4.5 | Hyperbolic groups | A non-residually-finite and a nonsofic one exist: OpenAI, 23 Sep 2026; Sandhu-Thom arXiv:2610.24836 | `nonsofic-hyperbolic-group`, `non-residually-finite-hyperbolic-group`: established by citation | Nothing |
| 4.6 | Is there a nonhyperlinear hyperbolic group? | I found no answer | `nonhyperlinear-hyperbolic-group`: open | Open |
| 4.7 | Is Higman's group sofic? | **Open** as of 25 Nov 2026: Fisher-Gardam-Sanchez-Peralta arXiv:2611.34571, which shows its group algebras are stably finite | `higman-group-is-sofic`: open | Open |
| 4.8 | Are Deligne's central extensions sofic or hyperlinear? | *Sofic:* no for genus g at least 5, and the same for the quotients by mZ, m at least 3 (Thom arXiv:2612.24298v1, 15 Dec 2026). **Open** for g = 2, 3, 4. *Hyperlinear:* **open** in every genus; that paper announces, without proof, that Dogon has shown the extension for g = 8 is not hyperlinear | `thom-deligne-extensions-nonsofic-in-genus-at-least-5`: established by citation; one agent read the proof and found no error. `deligne-triple-cover-is-sofic` (g = 2, m = 3): open | Genus 2 to 4 |
| 4.9 | Are Burger-Mozes and other irreducible lattices in products of trees sofic? | Some irreducible lattices that are not residually finite are sofic. For some published lattices this follows at once from known results; a search found no paper that states it. **Open** for the virtually simple lattices, Burger-Mozes included | `non-rf-irreducible-tree-lattice-is-sofic`: established, reviewed. `radu-bmw-lattice-sofic`, `wise-lattice-is-sofic`: open | Section 7, item 2 |
| 4.10 | Tarski monsters | Nonsofic ones exist. Ersoy arXiv:2610.42140, a preprint, with open Questions 6.1 to 6.5 | `ersoy-nonsofic-tarski-monsters`: established by citation. Question 6.3 is answered in `periodic-minimal-nonsofic-group-unbounded-exponent`, given a preprint | The other questions |
| 4.11 | Are Higman's groups on five or more generators sofic? | I found no answer in the literature | Yes: `higman-groups-on-five-or-more-generators-are-sofic`, for all Baumslag-Solitar parameters; reviewed by agents. They are also MF | Nothing |
| 4.12 | Which extensions of higher-rank arithmetic groups by finite groups are sofic? | For finite-index subgroups of SL_d(Z), d at least 6: exactly the residually finite ones, given Section 2 of arXiv:2612.24298. I found no earlier statement of this | `finite-by-sl6z-lattice-sofic-iff-rf`, and for Sp_2g(Z), g at least 5, `finite-by-sp10z-lattice-sofic-iff-rf`: established from that preprint, reviewed by agents | d = 3, 4, 5, and Sp_2g(Z) for g = 2, 3, 4 |

## 5. Stability

| # | Question | Status today | Here | To finish |
|---|---|---|---|---|
| 5.1 | Are SL_n(Z), n at least 3, and other higher-rank lattices flexibly stable in permutations? | Yes for SL_d(Z), d at least 6, and Sp_2g(Z), g at least 5 (Thom arXiv:2612.24298v1, 15 Dec 2026). Announced there without proof: d at least 4 and g at least 3. **Open** and not announced: SL_3(Z), Sp_4(Z) | `thom-sl-and-sp-over-z-flexibly-p-stable`: established by citation; one agent read the proof and found no error. `sl3z-is-flexibly-permutation-stable`: open | SL_3(Z): a cosystolic bound with permutation coefficients |
| 5.2 | Is every amenable residually finite group Hilbert-Schmidt stable? | No. Eckhardt arXiv:2501.07791 | `amenable-flexible-hs-stability-is-strict-hs-stability`: established | Open. Printed as Question 5 in arXiv:2206.02268; the case abelian by Z is settled in arXiv:2507.14113. Not continued here |
| 5.3 | Is there a residually finite, Frobenius stable group without (T_2)? (arXiv:2512.09180, Question E) | Open in version 2, June 2026; I found no later answer | Yes: `rf-frobenius-stable-kazhdan-group-without-t2`, proved here on 2026-12-15 from published theorems, reviewed. The group is `GSp_2g(Z)`, `g` at least 3. Stronger: `rf-frobenius-stable-group-not-virtually-t2`, a group none of whose finite-index subgroups has (T_2), reviewed by agents | Exact criterion for finitely presented groups: `frobenius-stability-is-a-ground-state-trace-bound`. Open: are the uniform gap in `frobenius-stability-forces-degree-two-gap` and vanishing cup products sufficient? Is SL_3(Z) Frobenius stable (`sl3z-is-frobenius-stable`)? |
| 5.4 | Is SL_4(Z) stable in operator norm, and is its reduced C*-algebra MF? | *Stable:* no, and the same for SL_n(Z), n at least 4. For n at least 16 this is due to Bader-Lubotzky-Sauer-Weinberger, arXiv:2303.08943; for n from 6 to 15 it follows from published theorems; only n = 4 and 5 may be new. n = 3 is undecided. *MF:* I found no answer | `sln-z-not-matricially-stable-for-n-at-least-4`: established, reviewed. `sl4z-reduced-cstar-is-not-mf`: open; the route through stability is dead | Open |
| 5.5 | Is V, or F, permutation stable? | No. arXiv:2610.25415 | Equivalent to soficity by claims here, so settled by 4.1 | Nothing |
| 5.6 | Are fundamental groups of closed orientable surfaces flexibly stable in the normalized Hilbert-Schmidt norm? | I found no answer. For permutations: yes, Lazarovich-Levit-Minsky | Yes: `surface-groups-are-flexibly-hs-stable`, proved here on 2026-12-15 from published theorems, reviewed by agents | A check by an outside expert |
| 5.7 | Is there a finitely generated, or finitely presented, group that is not permutation stable but polynomially testable? (Bradford arXiv:2604.14903, Question 5.3) | I found no earlier answer | Yes, both: `unstable-group-with-linear-query-tester`, a one-relator group of Baumslag. Proved here on 2026-12-15, reviewed by agents. The reason is simple: the relation has very few exact solutions | The same for residually finite groups |
| 5.8 | Is there a stable group that is not polynomially stable? (Becker-Lubotzky-Mosheiff arXiv:2204.04539, Problem 3; second half of Problem 2.16 in arXiv:2011.05234) | I found no earlier answer for finite systems of relations | Yes: `bs1m-is-stable-but-not-polynomially-stable`, the groups BS(1,m). Proved here on 2026-12-16, reviewed by agents. Not answered: Question 5.1 of Bradford arXiv:2604.14903, with similar words and another measure | The exact rate for BS(1,2) |

## 6. Actions and recognition

| # | Question | Status today | Here | To finish |
|---|---|---|---|---|
| 6.1 | Is every measure-preserving action of a sofic group sofic? (Paunescu) | No. Kun-Thom arXiv:2608.06222v3, Cor. 3.2 | `sofic-groups-in-paunescu-sofic-action-class`: refuted by citation. This repository adds that commuting sofic actions need not combine, `commuting-sofic-actions-need-not-combine`: Lean | Nothing for existence |
| 6.2 | Does SL_3(Z) have a nonsofic action? | I found no answer. For SL_d(Z), d at least 6: yes, given arXiv:2612.24298 | `sl3z-admits-nonsofic-action`: open; the action on unimodular lattices is sofic. `sl6z-has-nonsofic-doubles-and-mixing-actions`: established from that preprint. `ga-actions` works on SL_3(Z) | Stability of SL_3(Z) in finite actions would be enough, see the attempts in the claim |
| 6.3 | How hard is it to recognize soficity from a finite presentation? | I found no paper on it | Upper bound Pi-0-2, and complete for recursive presentations: written. `sofic-recognition-finite-presentations-is-pi2-complete`: open | A compiler that keeps the positive branch sofic |
| 6.4 | The same for MF and hyperlinear | I found no paper on it | MF: complete for finite presentations, written. Hyperlinear: undecidable, written | Exact level for hyperlinear |

## 7. Open questions that work here nearly answers

Ranked by value times closeness. The ranking is my judgment.

1. **2V has (T) and is not hyperlinear (4.3).** Both are proved in Lean, the second on main and (T) on the branch `palomar/brin-2v-kazhdan`; the written proofs were reviewed by AI agents of this program. No human expert has read them.
2. **Lattices in products of trees (4.9).** What is left: the virtually simple ones, Radu's lattice and Wise's lattice.
3. **A finitely presented linear sofic group that is not sofic (2.2).** The example in row 2.2, `EL_3(Z[N])` for an explicit sofic group `N`
   (`linear-sofic-nonsofic-in-every-characteristic`), is finitely generated and has property (T). A finitely presented example in every positive characteristic: `fp-linear-sofic-nonsofic-group`. Over the complex numbers that is open here.
4. **Recognizing soficity is Pi-0-2 complete for finite presentations (6.3).** Only the finite-presentation compiler
   is missing. Several gadget families are already ruled out here.
5. **Hyperlinear or linear sofic groups and surjunctivity (3.4, 3.5).** Groups that are not surjunctive now exist (3.1). Linear sofic nonsofic groups are the first real test
   cases for 3.5. For 3.4, the groups of Burton and Juschenko cannot be used in the one reduction recorded here (see the row).
6. **A nonsofic action of SL_3(Z) (6.2).**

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
- Claims marked established by the graph can still be wrong: many carry no review. Those that rest on 2026 preprints inherit their risk.
