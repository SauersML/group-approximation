VERDICT: correct
REVIEWER: ga-inclusions-ref-8
PROVER: ga-inclusions

This is a second reading. It describes the final versions with the checksums below. The first reading was of `6ae41328...` (claim) and `b618d3e6...` (proof). The changed parts were read as new, and both files were read again as a whole.

## Files read (shasum, SHA-1)

- T5-claim.md `48eef4a0cd58a8b7965740daff9cb44c547af75e`
- T5-proof.md `42ce7de801f33778b8d455f5826af215e26387c3`
- used: T1-claim.md `b13437ecb25bb44e369838749715efdddda39d6c`

The existence of a nonsofic hyperbolic group (Sandhu and Thom, arXiv:2610.24836) was taken as correct.

## What was checked, and how

By hand; the quoted theorems were compared with surveys.

**Part 1.** Every countable group embeds in a countable simple group; `Q` contains the nonsofic group `D`, so it is not sofic, and Theorem 2, part 3, applies. So `C` is found in `H`. The other implications are Theorem 1, part 2. Correct. A nonsofic group is really needed here: if all groups were sofic, there would be one degree only.

**Existence.** The map `P -> C` separates the generators, so the table of `F` occurs in the finitely presented group `P`. Correct, also if `1` is not in `F`, because an injective map that respects the products from `F` does not send an element `!= 1` of `F` to `1`. For existentially closed groups the finite table is a finite system that has a solution in `H x C`, hence in `H`.

**Boone and Rogers.** Miller's survey *Decision problems for groups: survey and reflections*, Theorem 3.13, says: "There is no uniform partial algorithm which solves the word problem in all finitely presented groups with solvable word problem." The bibliographic data are right. The proof uses it in this form. The algorithm of the Lemma never gives a wrong answer for any presentation, which is more than is needed.

**Lemma.** The first search stops exactly if `w = 1`. The second search gives only correct answers. It stops if `w != 1` and the group is found in `H`: the images of the generators in `H` satisfy the relators, because all prefixes (and the inverses of the generators) are in the finite piece. The maps `X -> H` can be listed and tested because `H` has a decidable set of trivial words, also if `H` is not finitely generated. Correct.

**Part 2.** Follows from the Lemma and part 1.

**Part 3 (changed: now for every `H` with solvable word problem).** Thompson's theorem is used in the right form: a finitely generated group with solvable word problem embeds in a finitely generated simple group with solvable word problem (Theorem 3.8 of the survey arXiv:2306.16356). `B x D` is finitely generated and has solvable word problem. If `Q <= H`, then `Q` is found in `H`, and so is its subgroup `B`; contradiction. The Lemma holds for countably generated `H`, so nothing else is needed for the general case. `H' = H x Q` has solvable word problem, and it is finitely generated if `H` is. `H' <= H` gives `Q <= H` by transitivity, and `H' <=_1 H` gives `H' <= H`. So `H'` is strictly above `H` for both relations. Correct.

**Consequences.** Correct.

**The remark on Questions 2.1.4 and 2.1.5 of arXiv:1901.02445 (new).** The questions are quoted correctly: "Does every locally universal group contain an e.c. group?" and "Can a locally universal group every [ever] be finitely presented?". In the paper a group is locally universal if every group embeds in an ultrapower of it. This is the third property of part 1; groups that are not countable make no difference, because a finite piece of a table lies in a countable subgroup. So Higman's group is finitely presented and locally universal, and the answer to the second question is yes. The paper quotes from Higman and Scott, *Existentially closed groups*, Corollary 6.10, that no existentially closed group embeds in a finitely presented group; this theorem was not checked here. With it, the answer to the first question is no. The remark is right and fairly worded. arXiv lists one version of the paper, and the copy on the author's page has the same two questions. One more web search found no printed answer.

## Changes since the first reading

Both required credits were added: Miller's Corollary 3.14, and Goldbring for the notion of a locally universal group. The front matter no longer says that the word problem part is new. Part 3 and the title now agree. Nothing further is required.

## Optional changes

- The remark says that Higman's group "answers both". Say how: no to the first question, yes to the second.
- Part 2 has a shorter proof without Boone and Rogers. If every group is found in `H` and `H` has solvable word problem, the two searches solve the word problem in every finitely presented group, against the theorem of Novikov and Boone. The theorem of Boone and Rogers is needed for part 3 only, where `B` has to have solvable word problem.

What was not found in print: that a group above all others for the weak relation `<=` is already locally universal, and part 3.

## Edge cases

`H` trivial or sofic: part 3 gives a nonsofic `H'`. `H` finite: the same. `H` not finitely generated: see above. All fine.

## Prior art

Credited in the claim: Miller's survey, Corollary 3.14, and Goldbring, arXiv:1901.02445. See also Goldbring, Kunnawalkam Elayavalli and Lodha, arXiv:2006.14048. The queries are in the review of `imitation-order-carries-the-sofic-radical`.

## Weakest point

Part 1, from "every group is below `H`" to "every finite table occurs in `H`". It rests on the existence of a nonsofic group and on Theorem 2, part 3, for simple groups. Both are used correctly.
