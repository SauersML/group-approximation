---
rg: 2
id: top-imitation-degree-proof
kind: route
title: Hide any group in a simple nonsofic group, which must embed in the labels; then the theorem of Boone and Rogers excludes solvable word problems
target: top-imitation-degree-is-never-decidable
requires:
  - imitation-order-carries-the-sofic-radical
  - kazhdan-hyperbolic-group-with-no-sofic-quotient
---

Say that a group `C` is *found in* `H` if every finite piece of its multiplication table occurs in `H`, that is, if `C` embeds in an ultrapower of `H`. Let `D` be a finitely generated nonsofic group with solvable word problem, for example the hyperbolic group of the required claim.

**1.** If every group is found in `H`, then every group is below `H` in one piece, by Theorem 1 of `imitation-order-carries-the-sofic-radical`. Conversely, let every group be below `H`, and let `C` be a group. Every countable group embeds in a countable simple group, so there is a countable simple group `Q` that contains `C x D`. It is not sofic, because `D` is not. By Theorem 2, part 3, of the required
claim, `Q` is found in `H`, and so is `C`.

*Existence.* Let `U` be a finitely presented group that contains every finitely presented group (Higman). Let `F` be a finite subset of a group `C`, let `X = F u FF u {1}`, and let `P` be the group with generators `X` and relators `f f' (ff')^(-1)` for `f, f'` in `F`. The map `P -> C` shows that the generators are different in `P`. So the table of `F` occurs in `P`, hence in `U`. For existentially closed groups
it is well known.

**2 and 3.** The theorem of Boone and Rogers (Math. Scand. 19 (1966), 185--192; Theorem 3.13 in Miller's survey) says that there is no partial algorithm that, given a finite presentation and a word, decides whether the word is `1`, and that gives an answer, a correct one, for every presentation of a group with solvable word problem.

**Lemma.** Let `H` be a group with solvable word problem (countably generated, with a decidable set of words that are `1`). Then some finitely presented group with solvable word problem is not found in `H`.

*Proof.* Suppose that all of them are found in `H`. Given a finite presentation `<X | R>` and a word `w`, do two searches at the same time. In the first, list all consequences of `R`, and stop with the answer "`w = 1`" if `w` occurs. In the second, list all maps `X -> H`, and stop with the answer "`w != 1`" if one of them satisfies the relators `R` and does not send `w` to `1`; this can be
checked, as `H` has solvable word problem. Both answers are correct whenever they are given. Let the presented group `B` have solvable word problem. If `w = 1` in `B`, the first search stops. If `w != 1`, then, as `B` is found in `H`, a finite piece of its table that contains all prefixes of the relators and of `w` occurs in `H`, and the second search stops. This contradicts the theorem of Boone and Rogers. QED

Part 2 follows from the Lemma and part 1.

For part 3 let `H` have solvable word problem and let `B` be as in the Lemma. The group `B x D` is finitely generated and has solvable word problem. By Thompson's theorem (*Embeddings into finitely generated simple groups which preserve the word problem*, 1980) it is contained in a finitely generated simple group `Q` with solvable word problem. `Q` is not sofic. If `Q` were below `H`, then
`Q` would be found in `H`, and so would `B`, a contradiction. Let `H' = H x Q`. It has solvable word problem, it is finitely generated if `H` is, `H <=_1 H'`, and `H' <= H` would give `Q <= H`. So `H'` is strictly above `H` for both relations. QED

**Consequences.** If all groups are found in `H`, then a quasi-identity that holds in `H` holds in all groups.
