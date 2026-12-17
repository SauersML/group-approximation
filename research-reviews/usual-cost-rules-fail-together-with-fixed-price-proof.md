VERDICT: correct
REVIEWER: fresh-referee-cost-1
PROVER: ga-uses

# Report on `usual-cost-rules-fail-together-with-fixed-price` and its proof

One AI agent that had not written the pages read them on 16 December 2026. It read two claims with their proofs and 19 smaller changes in one go, and this is its whole report. "Page 1" is `usual-cost-rules-fail-together-with-fixed-price`, "page 2" is `one-action-has-cost-one-and-bernoulli-has-infinite-cost`; this file belongs to page 1.
"P/new" is the folder with the changed old pages.

**Verdicts**
- `usual-cost-rules-fail-together-with-fixed-price`: **correct.** Items 1–6 are proved. Repairs are needed only in the framing, one dependency and one reference.
- `one-action-has-cost-one-and-bernoulli-has-infinite-cost`: **correct.** One misdescription of Lemma 3.3 needs repair.

**The hard places, checked line by line**
- **Quotations.** Theorem 1.1, Lemma 2.1 and Proposition 2.4 are quoted correctly. Lemma 3.3 with S = id, T = R_T and Q = R_(Γ_i) gives (2), because κ(S) = 1 and κ(T) = 0.
- **Page 1, §1.** The induction is right. For 99 ≤ r ≤ M−1, all heights used lie in [r−99, r−1].
- **Page 1, §3.** The entropy bound, ergodicity and all cost inequalities have the right direction.
- **Page 1, §6.** All four points hold: generation (both P_100 and P_(-1)), fixed price one of each P_k, infinite outer order, and N not finitely generated.
- **Page 2, §3.** Every step is legitimate if the cost is finite. The restriction to each copy is right.
- **Gaboriau IV.15**, read in the author's PDF: "R = R1 ∗R3 R2 une relation (SP1), produit amalgamé de deux relations R1 et R2 qui sont de coûts finis au dessus de la relation hyperfinie R3 alors : C(R) = C(R1) + C(R2) − C(R3)." This is exactly what is used.

**Errors and gaps**
1. **`fpbs-bernoulli-weak-class-cheap-approximability`, Attempts, "Products with finite transitive actions" (old text, now contradicted).** It says C(s × Γ/N) = C(s) for every N of finite index. Theorem 1.1 refutes this with N = χ^-1(MZ).
   - The mistake: Gaboriau VI.19 is about the infimum cost of groups. For a single action his proof gives only C(s|N) − 1 ≤ [Γ:N](C(s) − 1).
   - Proposed: "Only C(s × Γ/N) ≤ C(s) holds, and it can be strict (OpenAI). For Γ, the cheap products X × Z/M with M → ∞ still do not approach s̃. Half of the heights form an almost invariant set, which `fpbs-bernoulli-class-approximants-are-almost-ergodic` excludes."
2. **Claim page 1, "In plain words".** "Many other rules … would have been true if the cost depended only on the group. For six of them …" is not justified for items 4 and 5.
   - Fixed price is not known to give cost = 1 + β_1. `fpbs-relative-fixed-price-fg-pairs` itself says its derivations from fixed price fail.
   - Proposed: "Several other rules for the cost had been proposed. Some would follow if the cost depended only on the group, others are separate conjectures. Six of them fail for the same group."
3. **Proof page 1, §4, Morse deficit.** It uses Theorem B of `fpbs-bernoulli-morse-collapse-criterion`. That page is only "PROPOSED ESTABLISHED" and is missing from `requires`. Theorem A is enough and more elementary.
   - Proposed: "Removing the matched edges leaves a generating graphing of cost |S| − μ(M), so |S| − μ(M) ≥ 1 + η. As β_1 = 0, m(R) ≥ η for every R."
   - Add the page to `requires` and mention its status.
4. **Proof page 2, §2, after (2).** "One may remove edges of total measure 1 − ε" is not what Lemma 3.3 says. The remaining edges are also moved, and Remark 3.5 disclaims any inclusion.
   - Proposed: "one may delete edges of total measure at least 1 − ε and move the endpoints of the others inside their classes, so that together with R_T they still generate."
5. **Claim page 1, item 3 and "What stays open".** The title's "lower semicontinuity at the Bernoulli shift" can be confused with the weak-class statement, which is still open.
   - Say "in the weak* topology on L^Γ". Add `fpbs-bernoulli-weak-class-cost-lsc` to the open list.
6. **Claim page 1, "What is known".** Item 2 without the explicit cost already follows from OpenAI and `fpbs-weakly-mixing-half-is-fixed-price-without-t` (ESTABLISHED), since Γ lacks (T). Cite it. For item 5, say that δ_X ≥ η is proved in OpenAI's Section 8.
7. **Small points.**
   - Page 1: W needs a base that is not one point.
   - Page 1, (Z): P is countable, and small sets meeting every t-orbit exist because these orbits are infinite.
   - Page 1, §1: `Z` denotes both the action and the integers. Rename the action.
   - Page 1, §6: cite Gaboriau VI.26(a).
   - Page 2, §2: (1) starts at n = 1. In §3 take n ≥ 1, so that R_T ⊂ R_(Δ_n).
   - Page 2, §4: replace "from memory" by the wording above.

**Pages in P/new**
- `bernoulli-weak-class-cheap-approximability`: "not both true" is right. Replace "Which of the two fails is open" by "At least one fails; which, or whether both, is open." Also fix item 1.
- `bernoulli-weak-class-cost-lsc`: same change to the last sentence.
- `bounded-cost-fg-torsion-quotient`: right.
- `bounded-cost-just-infinite-faithful`: right.
- `bounded-cost-locally-finite-outer`: right.
- `bounded-cost-outer-cyclic-extension`: REFUTED is right. `distinct_from` still says "open".
- `compact-extensions-preserve-cost`: right.
- `cost-betti-for-finitely-presented-groups`: right.
- `cost-lsc-at-bernoulli-shift-measures`: right.
- `finite-cost-groups-free-actions-have-finite-cost`: right.
- `fixed-price-countable-from-finitely-generated`: vacuous, right.
- its `-is-empty` route: right.
- `fixed-price-non-amenably-generated-from-fg`: vacuous, right.
- its `-is-empty` route: right; write "every countably infinite group that is not generated by …".
- `morse-deficit-vanishes-for-full-presentations`: REFUTED is right, through item 3.
- `normal-subgroup-bounded-cost-fixed-price-one`: right.
- `relative-fixed-price-fg-pairs`: right.
- `relative-fixed-price-free-pairs`: REFUTED is right. "Other pairs stay open" is too broad, because normal, commensurated, finite-index and cyclic K and free factors are settled. Write "Other malnormal pairs stay open". Name the locally free page, and say that its route through this claim is dead.
- `relatively-weakly-mixing-extensions-preserve-cost`: right.

**Not checked**
- OpenAI's proofs, as instructed (Sections 5–7 were not read in full).
- Seward's Corollary 6.1 and the weak-mixing lemma, beyond your own pages.
- Whether the questions called open are open in the literature, and any claim of novelty.
- The long Attempts sections, except where quoted. The Morse and non-amenably-generated pages were read only in their first 9000 characters.
- The folder `new2`, and the pages that are in `base` but not in `new`.

# Note of the author

All repairs asked for under "Errors and gaps" and "Pages in P/new" were made after this report. The reader has not seen the repaired text.

On 17 December 2026 the first item under "What stays open" on the claim page was changed: the case of a finitely generated `N` is now decided by `openai-group-without-fixed-price-is-free-by-cyclic`. The reader has not read this. No statement and no proof changed.
