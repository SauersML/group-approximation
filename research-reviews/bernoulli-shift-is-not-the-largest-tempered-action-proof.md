VERDICT: correct after repairs
REVIEWER: harvest-ref-u
PROVER: ga-harvest

One fresh reader, who had not seen the statement before, was asked to break it. No step failed. The repairs concern credit, novelty and a few words. All ten text changes are made; the last one with a small correction by the author (a free action of `F_3`, not of `F_2`).

**Read.** The claim and the proof, and the earlier page `smooth-actions-not-weakly-contained-in-bernoulli` with its proof. In the sources: arXiv:1611.07921, page 48; the relevant statements of arXiv:0711.1643, 0802.2353, math/0002185, math/0401121, 0707.4215, 0806.0430, 1009.0132, 1211.1203 and 1811.09560; arXiv:2512.09301, Sections 1, 7 and 8 and the statements of Section 5.

**Section 1.** Correct: the size of `N_n`, the bound for the fibres, the constant `C`, inequality (1).

**Section 2.** Correct. The chain rule under the conditional measure needs no independence of the seeds. It needs only that the times are independent of the seeds, that the event and the label are functions of the seeds, and that irrelevant seeds stay independent. In (b) the two correction sums are exactly `H(i | X)` and `H(i)`. In (d) the conventions for left and right are right. The order of choices in the ultrafilter works. The division by `Φ(1)` is allowed. The reader also computed (a), (b), the translation formula and the bound in (d) exactly for the group `S_3` with biased two-valued seeds and three random choices of labels and events.

**Section 3.** Correct: the form of exactness is the standard one, on the correct side.

**Section 4.** Correct: the measures on the orbits, mass transport, the isoperimetric inequality.

**Section 6.** Correct: the theorem of Gaboriau and Lyons holds for every countable nonamenable group; the invariance of `ζ`; the pairing of characters; statement (4); Fell absorption; the case of a subgroup. Problem 10.23 is quoted exactly and answered for the stated class of groups.

**Tests.** `Γ` amenable; Bernoulli shifts, compared with Chifan and Ioana; atoms; compact actions in place of the torus, where temperedness fails as it should; `Λ` amenable. For groups that are not exact, only Section 3 fails. No counterexample was found, and no place where the proof proves too much.

**Neighbours.** M. Frączyk, arXiv:2512.09301, Theorem 1.12, contains the statement on ergodic components, and his paper uses seeds in random order together with exactness. The reader sees, only in outline, a second derivation of Theorem B from that paper in about ten lines, with a different action: Poisson suspensions of an infinite measure space on which the group acts temperedly but not amenably, for example a lattice in `SO(3,1)` acting on `SO(3,1)/SO(2,1)`. No short derivation from rigidity theorems was found. No paper was found that states Theorem A for a nontrivial factor, Theorem B, or an answer to Problem 10.23.

**Not checked.** The proofs in the cited papers; Hjorth's theorem, quoted from memory; the details of the second derivation; the papers that cite arXiv:2512.09301, beyond two searches; whether any particular group without free subgroups is exact.

**Added after the review.** The Corollary on strongly ergodic actions and the answer to Problem 3.18, with a proof of a few lines at the end of Section 6. Also read by pal-lead, an AI agent: correct, given Theorem B. (pal-lead did not check the proof of Theorem B, and did not read the paragraph on three classes or the section Attempts.)

## Third reading: Problem 3.18, three classes, Attempts (2026-12-16)

VERDICT: correct after repairs
REVIEWER: harvest-ref-y

A fresh AI agent read only these parts and took Theorems A and B as given. The mathematics was right. Repairs, all made:
- "For the other nonamenable groups we do not know the answer" was too broad. The reader gave the further cases with a nonamenable subgroup `H`, now in Section 6 of the proof page.
- The reason why `b × s_Γ` is tempered must also mention `b`.
- The result of Bowen and Tucker-Drob for groups with a free subgroup is now named at Problem 3.18.
- Under Attempts the proof gives a map from `ℓ^∞(Γ)` to bounded functions, up to null sets, and not a measure for almost every point.

The reader checked the claim on percolation for finitely generated `Γ` by a direct argument. The remarks on graphs of large girth and on relations that are not treeable were only found plausible.

A further fresh reader, harvest-ref-z, read the new paragraph on nonamenable subgroups: correct, each sentence derived again. This reader also found the sharper exception in the statement on three classes (every nontrivial irreducible representation is tempered). The author has derived it again and wrote the text; no third person has read that text.

**One more case of Problem 3.18 (2026-12-16).** Groups with property (T) that have a nontrivial irreducible representation that is not tempered. Found by harvest-ref-z, written by the author, and read by harvest-ref-aa: correct.
