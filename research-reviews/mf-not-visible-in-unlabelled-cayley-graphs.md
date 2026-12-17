VERDICT: correct
REVIEWER: qi-reader-5
PROVER: ga-qi

Date: 16 December 2026

This is a second reading of the additions only; the proof as a whole was not refereed again.

"Correct" means: no added sentence makes the theorem or a step of the proof wrong. Four places should still be repaired (next section). Two of them concern how other work is described, one a word that cannot be meant literally, and one a missing conclusion in the plain note.

## To repair

1. **Statement page, "Other meanings of the word", first sentence.** "Some authors ask more: that the full group C*-algebra, or the reduced one, embeds ..." is not supported as it stands.
   - For the *full* algebra I found no author who calls the group MF in this sense. Shulman speaks of groups whose full C*-algebra is MF, and keeps "MF group" for the weak meaning (Definition 3).
   - For the *reduced* algebra, Schafhauser (arXiv 2306.02498, Definition 1.1) asks for still more: the matrices must also approximate the canonical trace.
   - Repair: "There are stronger properties: that the full group C*-algebra, or the reduced one, embeds in an algebra as above. Some authors call a group MF only if matrices approximate the norm of the reduced algebra and also its trace (Schafhauser, https://arxiv.org/abs/2306.02498, Definition 1.1)."
   - The rest of the paragraph is true, also with the trace condition added.

2. **Statement page, "What was known", the sentence on Theorem A.8.** The content is right, but conditions are missing, and the main difference to our case is not named.
   - The theorem (page 26), in our words: let `Gamma < G` have property (T), let `H = t Gamma t^(-1)` be a proper subgroup of `Gamma`, and let `G` act by automorphisms on a countable Boolean group `A` such that `Gamma` and `H` have different fixed points in `A`. Then the semidirect product of `A` and `G` is not MF.
   - So there the *whole* group `G`, with `t`, acts on one commutative group. In `E_2` only `P` acts on `A`; `t` does not, and the conjugates of `A` are free from each other. This is why A.8 does not apply. The page gives only the second reason, the equal fixed points.
   - Repair: "F. Fournier-Facio, in the appendix to https://arxiv.org/abs/2610.09524, Theorem A.8, replaces the wreath product by any semidirect product of a countable Boolean group `A` with `G`, if the smaller group has more fixed points in `A`. There all of `G` acts on `A`. In `E_2` only `P` acts on `A`, and the conjugates of `A` are free from each other. Also, `P` and `t P t^(-1)` have the same fixed points in our `A`, only `1` and `c`; the difference shows only in the characters of `A`."
   - Delete "(we know this one from a summary)". It has now been read in the original.

3. **Statement page, "Open", first question with the added bracket.** "Such a pair for hyperlinear groups" cannot be meant literally: the pair of the theorem is sofic, and sofic groups are hyperlinear.
   - Also, the bracket needs one more step. Thom's preprint (page 11) announces that Dogon proves that the Deligne extension `E_8` of `Sp(16,Z)`, with infinite cyclic kernel `Z`, is not hyperlinear. This is not yet a pair with the same Cayley graph.
   - The step is short. `E_8` embeds in the product of its quotients `E_8/mZ`, so one of these is not hyperlinear. It has the same unlabelled Cayley graph as `Sp(16,Z) x Z/m`, for suitable generators, and this group is residually finite. So "would give one" is true.
   - Repair: "Are there two groups with the same unlabelled Cayley graph of which exactly one is hyperlinear? (Thom's preprint announces a proof by A. Dogon that the Deligne extension of `Sp(16,Z)` is not hyperlinear. Then some quotient of it with finite central kernel `Z/m` is not hyperlinear, and this quotient and `Sp(16,Z) x Z/m` are such a pair.)"

4. **Plain note, "Matrices with small mistakes".** The conclusion is missing. The paragraph never says which of the two groups can be imitated by matrices.
   - Repair, at the end: "So the group with the turn cannot be imitated in this way. The group without the turn can."
   - In the same sentence, "a group and its smaller copy have equally many fixed vectors" is true only because `t` lies in the big group and turns one into the other. For matrices with mistakes it also needs property (T) of `P`. Repair: "... in a matrix algebra `P` and `tPt^-1` have equally many fixed vectors, because `t` carries one to the other. (With small mistakes this still works, because `P` is a very rigid group: it has Kazhdan's property (T).)"

## Unclear places, all small

- **Definition.** Carrion, Dadarlat and Eckhardt use increasing sizes `n_k`, Shulman uses the sizes `1,2,3,...`, the page allows any `d_n`. These give the same groups (add identity blocks). Half a sentence would help. Eckhardt, arXiv 2608.28772, Definition 4.1, has exactly the form of the page.
- **"`C^*(V)` is not finite."** A reader may take this for "infinite-dimensional". Better: "is not a finite C*-algebra: it contains an isometry that is not unitary. Every subalgebra of an algebra as above is finite, and `C^*(V)` lies in `C^*(E_1)` and in `C^*(E_2)`".
- **"MF is not shared by all uniform lattices in a locally compact group."** Better: "in one and the same locally compact group".
- **Credit to Eckhardt.** Not only step (3.3) is there. The passage to conjugation on matrices with a rescaled Hilbert-Schmidt norm, our step (3.2), is the method of his proof of Theorem 4.3 (page 5). One clause should say so.
- **A further source.** The appendix, page 25, says that similar criteria for groups that are not MF were found independently in a second manuscript, which it cites. Eckhardt's Section 1 mentions the same work. The page may want to cite it too.
  *Order of events (added on 16 December 2026 by main-keeper, not by the reviewer): the second manuscript is this repository's own, `non_mf_groups_exist.tex` (public since 13 August 2026, at first with another example; so is a complete Lean proof that groups exist that are not MF, and a Lean proof was registered at Palomar on 24 August 2026). Eckhardt's paper followed on 28 August.*
- **Proof page, Section 1.** The new sentence on the star does not say what the groups at the leaves are. Add: "and it meets `v D v^(-1)` in `A_(vP)`, where `D` is `P x A` or `A x| P`".
- **Proof page, (3.3).** "The groups `P` and `T` have property (T), because `T` is conjugate to `P`" gives the reason for `T` only. Better: "`P` has property (T), and so has `T`, because it is conjugate to `P`".
- **Proof page, external inputs.** The book on property (T) is cited without a place. For Elek and Szabo one can add "items 1 and 3".
- **Page of the other author, Section 5.** The order is turned round: the tree is replaced after the embedding was taken from it. Better: "First replace the tree by the invariant subtree spanned by one orbit of vertices. Then item 1 embeds ...".
- **Status line of the statement page.** It can now say that the additions were read by a second AI reader.

## What I checked

**The added sentences on the statement page.**
- Definition: agrees with both references.
- Lattices: each group acts faithfully and simply transitively on the vertices of a connected locally finite graph. So it is discrete and cocompact in the automorphism group, which is locally compact and second countable. Two lattices in one such group are measure equivalent. Both consequences are true.
- Other meanings: if the full or the reduced algebra embeds, then the group embeds in the unitary group (Shulman, page 4), so `E_2` fails for every stronger meaning. `V` is exactly the ascending HNN extension in Eckhardt's Theorem 3.1, for `(v,g) -> (2v,g)`, and the theorem includes all groups that contain it. So `C^*(E_1)` and `C^*(E_2)` are not finite, and part 2 is false for the full algebra.
- Eckhardt: Theorem 3.1 is step (3.3), for every unital finite C*-algebra. Example 3.2 names the group `Z^3 x| SL_3(Z)`. Theorem 4.3 gives wreath products that are not MF. All as the page says.
- Fixed points: `SL_3(Z)` fixes only `a = 0`, so the fixed points of `P` and of `t P t^(-1)` in `A` are `1` and `c`. The character `psi_0` is fixed by `t P t^(-1)` and moved by `P`. True.

**Elek and Szabo, Theorem 1 (page 4).** It covers both uses. Item 3: if `N` is normal in `G`, `N` is sofic and `G/N` is amenable, then `G` is sofic. Item 1 contains direct limits, and an increasing union is a direct limit with injective maps.

**The changed places of the proof page.** None of them breaks a formula or a step.
- Section 1: the quotient of the tree by the kernel is a star with centre `V`, leaves `V/P` and trivial edge groups; so the kernel is the free product of the `A_x`. `A` has 16 elements, so `A'` has 15.
- Section 2: `c` is fixed by `P` and `A` is commutative, so `c` is central in `A x| P`.
- (3.3): I multiplied out both products. The two facts now named are the ones that are needed, and all mixed terms vanish.
- (3.4): the bound of the rank gives the inequality, the orthogonality gives the limit.
- The remark on `E_1` and the new wording on the normalized Hilbert-Schmidt norm are true.
- End of Section 4: true, and in the right order.

**The page of the other author.** Both corrected sentences are true. A unitary that moves a fibre to an orthogonal fibre gives `sqrt(2)` for vectors in one fibre. The subtree spanned by one orbit of a countable group is countable and invariant, and the kernel still acts freely on it. Added after a later look: item 1 of `free-kernel-tree-actions-embed-in-free-generalized-wreath` is stated for every tree with a free normal kernel, so it applies to the smaller tree, as the correction needs. I read its statement and the proof of item 1 and found no error.

**The plain note.** The new paragraph says nothing false about the pair; see repair 4 for what is missing. "No preprint is needed" is right for the theorem, because step (3.3) is proved on the page. Problem 3 and its explanation are fair. In Problem 3, "would give a pair" needs only groups that look the same from far away, and the step in repair 3 covers it.

## Sources opened, all as PDF

- arXiv 1210.4050: pages 4 to 7 (Definition 2.7 is on page 7).
- arXiv 2603.13564v3: pages 1 to 6, 18 and 19 (Definition 3 and footnote 2 are on page 4).
- arXiv 2608.28772v1: all 7 pages (Theorem 3.1, Example 3.2 and Theorem 4.3 are on page 3).
- arXiv 2610.09524v2: pages 1 to 3 and 23 to 33 (Theorem A.8 is on page 26, its proof on pages 26 to 28).
- arXiv math/0305352v1: pages 1 to 6 (Theorem 1 is on page 4).
- arXiv 2612.24298v1: all 12 pages looked through (the announcement is on page 11).
- arXiv 2306.02498v2: pages 1 and 2 (Definition 1.1 is on page 2).

## Not checked

- The unchanged parts of the proof, beyond what the changed sentences touch.
- The proofs in the cited papers. I read the statements, and skimmed the proofs of Theorem 4.3 and Theorem A.8 only for the comparison.
- The book on property (T) and the two papers of Malcev; I did not open them.
- The pages of the repository that are named for comparison, and items 2 and 3 of `free-kernel-tree-actions-embed-in-free-generalized-wreath`.
- Whether the reduced algebra of `E_1` is MF.
- Novelty, and the count of web searches given on the page.
- No computation and no formal proof.
