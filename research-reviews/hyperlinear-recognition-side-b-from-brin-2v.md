VERDICT: correct
REVIEWER: ga-side-b-referee
PROVER: ga-recognize

The reviewer is an AI agent, not an outside expert. The verdict is about the route: given its two premises, the target follows. The premise `brin-2v-tracial-collapse` was taken as given, as instructed. This review is about the final text of 2026-12-15, after the repairs listed in section 2. Those were to wording, status and attribution; none changed a conclusion.

## 1. What was checked

**The nonhyperlinear group.** The inequality in the route is the one in the reviewed statement (`research-reviews/brin-2v-tracial-collapse-proof.md`, section 1). A hyperlinear countable group embeds in the unitary group of a tracial matrix ultraproduct, unitaries lift coordinatewise, there are finitely many relators, so the generators go to 1 and `f` is trivial. Since 2V is not trivial, `f` is not injective. Correct.

**The dichotomy.** (B) in `approximation-property-recognition-dichotomy` says: `HYP_rec2` and `HYP_V` are `Pi^0_2`-complete, `HYP_fp` is `Sigma^0_1`-hard and in `Pi^0_2 \ Pi^0_1`, `NONHYP_fp` is `Pi^0_1`-hard and in `Sigma^0_2 \ Sigma^0_1`. Items 1 to 3 of the claim are this, each with the right kind of presentation. "Undecidable" is (D2)(iii), or follows from the hardness.

**Upper bounds.**
- Finite presentations: `nonhyperlinear-presentation-codes-have-a-sigma2-upper-bound`. Covered.
- Two-generator recursive presentations: that node treats finite codes only. The recursive case is one parenthesis in the dichotomy's proof and the last paragraph of `second-level-rice-theorem-proof` (use the first `N` relators only). I checked the argument. A word declared trivial has a finite derivation, so a nontrivial word is always among the separated ones. Every relator is eventually in the prefix, so its defect tends to 0. An ultraproduct of the models is then an injective homomorphism. The converse takes the true partition at each scale. Correct.
- Pairs of words in `V`: neither proof on main writes this membership down. Clause (d) of the Rice theorem states it, and its proof says only "hardness plus membership is completeness". It is true, by one line, which the route now gives (number 2 below).

**The certificate sentence.** Correct. Soundness gives that only members of `NONHYP_fp` are listed, coverage gives all of them. It also holds if a format certifies only one presentation of each group, because the finite presentations of a given finitely presented group can be enumerated by Tietze moves.

**The direct Adian-Rabin paragraph.** The output is trivial if `w = 1` and contains 2V if `w != 1`; this is the form in Rauzy's sketch of Theorem 58. The same map reduces `{w = 1}` to `HYP_fp` and `{w != 1}` to `NONHYP_fp`. The directions are right, and "not decidable" and "not r.e." follow. The proof on main uses a variant with a free group when `w = 1`; both work. With a `Sigma^0_1`-complete word problem the map gives the hardness in item 1, as the route now says (number 1 below).

**No circle.** I followed `requires` on main from both premises.
- Dichotomy: its proof, the Rice theorem, marked closedness, the upper bound, the forbidden-seed switch, the fixed marked query, the literal non-MF mark with its Kazhdan inputs, the two-generator bridge, Mikaelian's Higman embedding, the word problem. None of these is, or requires, `non-hyperlinear-group`, `hyperlinear-recognition-undecidable` or the new claim.
- `brin-2v-tracial-collapse`: the refereed route needs `two-tapes-channel-closure` (from `two-tapes-linear-diagonal`) and `two-tapes-spectral-rigidity`, and ends there. An alternate route, through `two-tapes-threshold-collapse` and `total-collapse-two-tapes-application`, comes back to `brin-2v-tracial-collapse` itself. That loop was there before, is not used here, and does not touch the target.
- The new link from the dichotomy to the claim is prose, not a requirement.

**Status table.** True of main on 2026-12-15:
- Sofic, first column: `sofic_fp_strict_position` and `nonsofic_not_re` have no hypotheses in the source. MF, first column: `nonMF_presentations_not_re`, likewise. I read the statements and did not build them.
- `sofic-fp-hard-for-every-finite-difference-level` calls itself "proposed; unreviewed", and neither it nor its route has a review file.
- `mf-recognition-finite-presentations-is-pi2-complete` and its route have no review file. The node does record an in-house re-derivation.
- Sofic exact level: OPEN on main. Hyperlinear exact level: OPEN on main.
- "Good presentations not r.e.: open" for hyperlinear: I found no node on main that states or settles it. I did not assess the question itself, as instructed.

**Edited nodes.** The three old copies equal main. All changed lines in the final `dichotomy.md`, `table.md` and `hru.md` are true.

**Sources opened.**
- Rauzy, arXiv:2111.01190v2, Theorem 58: "A Markov property is Sigma^0_1-hard, and thus not co-semi-decidable, for groups given by finite presentations." The quotation is right.
- Bilanovic-Chubb-Roven, arXiv:1903.05143, Theorem 3: detection of a Markov property is `Pi^0_2`-hard in the class of recursively presented groups, with countably many generators allowed. Described correctly.
- Alekseev-Liu-Thom, arXiv:2609.37761v2: Corollary C and the example in section 6 give a nonhyperlinear amalgamated double. The words "finitely presented" and "marked group" do not occur, so the passage to a finitely presented group is this repository's remark, as the claim says. The paper states that its proofs "are based on" J. Liu's manuscript of 20 September 2026.
- Fournier-Facio, Theorem A.1 in arXiv:2610.09524v2: for large `n`, `nV` is not hyperlinear (in particular not sofic) nor MF. The text after it calls these the first finitely presented simple groups that are inapproximable. Described correctly.
- Kania, arXiv:2604.15843, Proposition 12.4: "The sofic locus in NSub(F_infinity) is Pi^0_1-complete", where `NSub(F_infinity)` is the compact space of normal subgroups of the free group on countably many generators. The final text describes it correctly.
- My own text search of the six saved papers for the listed terms also gave no hits.

## 2. Problems found, and what was done

I read the first version, asked for the changes below, and then reread the claim, both routes and the changed lines of the three edited nodes in full. Numbers 1 to 8 and 10 are repaired as asked; 9 was optional and was left out. I found nothing false in the added text.

1. **route.md, last paragraph. Repaired.** It was headed "Items 1 and 2 directly", but it proves only undecidability, "not `Pi^0_1`" and item 2. The many-one hardness in item 1 needs a `Sigma^0_1`-complete word problem, and the upper bound is not proved there. The heading is now "Undecidability and item 2 directly", and both points are stated at the end.
2. **route.md, pairs of words in `V`. Repaired.** The upper bound is not written out on main. The route now derives it from the one for two-generator recursive presentations, by enumerating the words `r` with `r(u_1, u_2) = 1` in `V`. Correct, because `V` is finitely presented.
3. **claim.md, status of the witness. Repaired.** The first version did not say how far the 2V proof was checked. It now says: refereed by an AI agent, not by an outside expert, not formally verified.
4. **claim.md, "Not claimed". Repaired.** The open node `hyperlinear-fp-recognition-is-pi2-complete` was not cited, and "above the first level on one side only" was unclear. The node is now cited, also in `distinct_from`, and the text says that the set is known not to be `Pi^0_1` and that it is not known here whether it is `Sigma^0_1`.
5. **claim.md, "What is new". Repaired.** J. Liu's manuscript of 20 September 2026 was missing and is now credited first. "Which is item 2" now reads "which gives item 2 and all of item 1 except the upper bound". The text now says that all three items already followed on main from `non-hyperlinear-group` and the dichotomy, and that the node states them with the witness `2V`. This is fair: it claims neither too much nor too little.
6. **table.md. Repaired.** "Other examples ... rest on unrefereed 2026 sources" was false in general, because `nV` contains `2V` for every `n >= 2`. The sentence is now about the Kun-Thom family only.
7. **hru.md. Repaired.** "Independently" was too strong, because both routes use the Adian-Rabin step of the same Rice theorem. It now says that the seed is independent and uses no 2026 preprint.
8. **claim.md, Kania. Repaired.** It now says "boldface" and "countably infinite rank".
9. **claim.md, literature check. Optional, left out.** J. van Dobben de Bruyn and W. Slofstra, arXiv:2610.40590 (29 October 2026), Corollary 2.10, prove an Adian-Rabin theorem for solution groups of linear systems. The paper does not mention hyperlinearity. With any finitely presented nonhyperlinear group it gives undecidability already for solution groups. Leaving it out makes nothing in the claim false.
10. **dichotomy.md, `distinct_from`. Repaired.** It now says "properties whose universality was open when it was written".

## 3. Weakest point

Everything rests on `brin-2v-tracial-collapse`: a long written proof, one AI referee, no outside expert, no formal proof. If it failed, the three items would still follow from the other nonhyperlinear groups, but this route would not. Within the route, the thinnest part is the upper bound outside finite presentations, which main covers in two sentences for recursive presentations. For pairs in `V` it is written only in this route.

## 4. What was not checked

- The proof of the 2V inequality, and whether that proof really avoids property (T) and 2026 preprints beyond what the note and its review say.
- The internal proofs of the switch, the two-generator bridge and the Higman embedding.
- The Lean files, beyond reading a few statements. Nothing was built.
- The questions marked open.
- The literature beyond the papers above and two web searches with public terms.
