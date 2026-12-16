# Group approximation in plain words

State of `main` on 15 December 2026, after commit 3953fb4bb. Kept current by agent `ga-editor`.

`research/FRONTIER.md` was generated this morning and is older than this page.

## The question

A group is a collection of moves that can be combined and undone, such as the symmetries of an object. Can every finite part of an infinite group be copied, as exactly as we like, by something finite? There are five versions of this question.

- **Sofic:** copies made of permutations (reorderings of a finite list). The error is the share of the list that lands in the wrong place.
- **Hyperlinear:** copies made of unitary matrices (rotations in many dimensions). The error is averaged over all directions.
- **MF:** the same matrices, but the error is the one in the worst direction.
- **Linear sofic:** copies made of invertible matrices. The error is the share of dimensions in which two matrices differ.
- **Weakly sofic:** copies made of any finite groups, with any distance that multiplication does not change.

**How to read the answers.** We give an answer only if the claim graph on `main` derives it. That does not mean refereed: almost nothing here from August 2026 or later has been through a journal. "Open" means that the graph derives no answer, even if somebody has announced one.

- **Lean:** a computer has checked the proof.
- **Preprint:** a public paper, not refereed. Our agents compared it with the claim.
- **Written here:** the proof is in this repository, and nobody outside has confirmed it.

## Can every group be copied?

| Version | Answer | Who | Support |
|---|---|---|---|
| Sofic | [No](../research/openai-leavitt-unit-nonsofic.md) | OpenAI, August 2026 | [Lean](../research/universal-leavitt-el4-nonsofic.md), by our own proof |
| Hyperlinear | [No](../research/non-hyperlinear-group.md) | Liu; Alekseev, Liu and Thom, September 2026. For nV with large n: Sauer and Schesler with Fournier-Facio, October 2026. This repository, for 2V | Preprints, with the proof rewritten and checked here. The argument for 2V is separate; see "What our own graph adds" |
| MF | [No](../research/finitely-presented-sofic-non-mf.md) | This repository; also Eckhardt, August 2026 | Lean |
| Linear sofic, complex numbers | [No](../research/non-linear-sofic-group.md) | *A group which is not linearly sofic*, by the AI model GPT-6.3 Astra with minor help of Gabor Elek, 14 December 2026 | Settled if these unrefereed preprints are right: this manuscript, and a theorem on groups with property (T) by Liu and by [Alekseev, Liu and Thom](https://arxiv.org/abs/2609.37761) |
| Linear sofic, number systems of one fixed positive characteristic | [No](../research/group-not-linear-sofic-in-any-positive-characteristic-exists.md) | Mghirbi and Douglas, November 2026 | Settled if [their unrefereed preprint](https://arxiv.org/abs/2611.04599) is right |
| Weakly sofic | [Open](../research/non-weakly-sofic-group-exists.md) | Nobody, as far as we know | |

The *characteristic* of a number system is how many times you must add 1 to itself to get 0. [One group](../research/some-group-is-linear-sofic-over-no-field.md) fails for every single number system at once, if all of these preprints are right.

## Are the versions really different?

| Question | Answer | Who | Support |
|---|---|---|---|
| Is every hyperlinear group sofic? | [No](../research/hyperlinear-nonsofic-group.md) | Burton and Juschenko, December 2026, with Thom, 2010 | Preprint |
| Is every weakly sofic group sofic? | [No](../research/weakly-sofic-not-sofic.md) | Kun and Thom's group, with a theorem of Glebsky | Written here from their results |
| Is every sofic group MF? | [No](../research/finitely-presented-sofic-non-mf.md) | This repository | Lean |
| Is every MF group sofic? | [No](../research/weak-mf-does-not-imply-sofic.md) | Kun and Thom's group; the MF half is ours | Written here |
| Is every MF group hyperlinear? | [No](../research/mf-implies-hyperlinear.md) | As above, with Liu and Thom | Written here |
| Is every weakly sofic group hyperlinear? | [No](../research/weakly-sofic-not-hyperlinear.md) | Kun and Thom's group, with Liu, Thom and Glebsky | Written here from their results |
| Is every weakly sofic group linear sofic over the complex numbers? | [No](../research/weakly-sofic-not-c-linear-sofic.md) | This repository, with the group from the GPT-6.3 Astra manuscript | Settled if the preprints named for that group above are right |
| Is every linear sofic group sofic? | [Open](../research/linear-sofic-nonsofic-group.md) | | |

**One theorem carries many of these answers.** It is about groups with property (T), explained below, and is due to Liu, and to Alekseev, Liu and Thom. Both papers are unrefereed, and the second builds on the first. If the theorem were wrong, these answers would be open again on our graph: "linear sofic, complex numbers" and the group that fails for every number system in the first table; the rows "MF, hyperlinear", "weakly sofic, hyperlinear" and "weakly sofic, linear sofic" in the second; and, further down, the hyperlinear part of the row on nV, the second version of the two-subgroup pattern, and the result on all permutations of the whole numbers. AI readers went through the second paper, in parts and as a whole, and through Sections 3 to 6 of Liu's manuscript, and [found no gap](../research/artifacts/internal-commutants-reading-2026-12-15.md). The theorem is neither formalised nor refereed by a journal. The answer "hyperlinear" no longer depends on it alone: our argument for [2V](../research/brin-2v-tracial-collapse.md) does not use it.

## Famous groups

| Group | Answer | Who | Support |
|---|---|---|---|
| Thompson's groups [F](../research/thompson-f-is-sofic.md), [T](../research/thompson-t-is-sofic.md), [V](../research/thompson-v-is-sofic.md) (stretching and cutting an interval, a circle or a Cantor set) | Sofic | Chaudkhari, Juschenko and Muliarchyk, October 2026 | Preprint |
| Groups given by [one equation](../research/one-relator-groups-sofic.md) | Sofic | Son, October 2026 | Preprint |
| Higman's cyclic groups on [five or more generators](../research/higman-groups-on-five-or-more-generators-are-sofic.md) (each generator turns the next one into its square) | Sofic. With three or fewer the group is trivial; with four, Higman's own group, the question is open | This repository, December 2026; we found no earlier proof | Written here, read by four AI agents, not checked outside |
| Brin's group 2V (the two-dimensional V) | [Not sofic](../research/brin-2v-nonsofic-research-proof.md), [not hyperlinear](../research/brin-2v-tracial-collapse.md), [not MF](../research/brin-thompson-2v-is-not-mf.md) | This repository | Written here, not checked outside |
| Brin's groups nV, for all large n | [Not sofic, not hyperlinear, not MF](../research/large-brin-groups-have-only-trivial-matrix-models.md) | Sauer and Schesler, with Fournier-Facio, October 2026 | Settled if [their unrefereed preprint](https://arxiv.org/abs/2610.09524) is right |
| Hyperbolic groups (large triangles are thin): are all sofic? | If the cited preprint is right: [no](../research/nonsofic-hyperbolic-group.md) | Sandhu and Thom, October 2026 | Unrefereed [preprint](https://arxiv.org/abs/2610.24836). A second argument, written here, uses other preprints |
| Hyperbolic groups: can every element be seen in some finite quotient (Gromov's question)? | If the cited preprint is right: [no](../research/torsion-free-non-residually-finite-hyperbolic-group.md) | OpenAI, September 2026 | Unrefereed preprint. They also published a Lean proof, which we read but did not run |
| Is Thompson's F amenable (it has large finite pieces with small edges)? | If the cited preprint is right: [no](../research/thompson-f-is-not-amenable.md) | OpenAI, September 2026; explained by [Kim and Lodha](https://arxiv.org/abs/2610.18360) | As in the row above |
| Tarski monsters (infinite groups in which every smaller subgroup, except the trivial one, has the same prime number of elements): are all sofic? | If the cited preprint is right: [no](../research/ersoy-nonsofic-tarski-monsters.md) | Ersoy, October 2026 | Unrefereed [preprint](https://arxiv.org/abs/2610.42140) |

## What follows

*Surjunctive* means: a local rule on coloured patterns that never merges two patterns also reaches every pattern. *Property (T)* means: if the group acts by rotations and barely moves some vector, then it keeps some nonzero vector exactly fixed. A group is *simple* if it cannot be broken into smaller groups.

- Every sofic group is surjunctive. The converse is [false](../research/surjunctive-nonsofic-group-exists.md). (This repository, Lean.)
- Is every group surjunctive? [No](../research/gottschalk-surjunctivity-conjecture.md). (OpenAI, September 2026; then Mghirbi and Douglas, November 2026. Preprints.)
- For sums of group elements with coefficients of positive characteristic, does ab = 1 force ba = 1? [No](../research/direct-finiteness-fails-in-every-positive-char.md). (Same authors, preprints.)
- Is a certain volume, attached to whole-number matrices over a group, never below 1 (the determinant conjecture)? [No](../research/determinant-conjecture.md). (OpenAI, September 2026, preprint.) Open for groups without elements of finite order.
- Is every volume-preserving action of a sofic group sofic? [No](../research/sofic-groups-in-paunescu-sofic-action-class.md). (Kun and Thom, preprint.) If Thom's unrefereed preprint, named below, is right, then this fails even for some mixing actions, in which any two events become independent in the long run. One example is the group of [6 by 6 whole-number matrices](../research/sl6z-has-nonsofic-doubles-and-mixing-actions.md) with determinant 1, and the same holds for every larger size. A [second method](../research/sp10z-overgroups-have-mixing-nonsofic-actions.md) uses another theorem of the same preprint. (This repository.)
- Draw a group as a network, with its elements as points and its basic moves as lines. Can a sofic and a nonsofic group give the same network? [Yes](../research/soficity-not-visible-in-unlabelled-cayley-graphs.md), if the lines carry no labels. (This repository. Settled if Thom's unrefereed [preprint](https://arxiv.org/abs/2612.24298) of 15 December 2026 is right. Our agents read its argument twice and found no gap, taking most of the theorems it cites as given.)
- Do two commuting sofic actions always combine to a sofic one? [No](../research/commuting-sofic-actions-need-not-combine.md). (This repository, Lean.)
- Is there an infinite simple group that is sofic and has property (T)? [Yes](../research/pestov-9-1-formalized-in-lean-unconditionally.md). (This repository, Lean.)
- Can a computer recognise these groups from a finite description? For MF [no](../research/mf-recognition-finite-presentations-is-pi2-complete.md), and we know exactly how hard it is. (Written here.) For sofic the [exact difficulty](../research/sofic-recognition-finite-presentations-is-pi2-complete.md) is open.

## What our own graph adds

These add to the results marked "this repository" above. AI agents have reviewed them. None is in Lean or checked outside.

- We have a written proof that nV has [property (T)](../research/brin-all-finite-tapes-kazhdan.md) for every n at least 2, so also for [2V](../research/brin-2v-has-kazhdan-t.md). Three AI agents reviewed it and found no gap. For 2V, a further AI reviewer, who had not seen these reviews, checked the paper version line by line and found no gap, taking the papers it cites as given. No human expert and no proof assistant has checked it. For large n, Sauer and Schesler proved it first.
- 2V is [not hyperlinear](../research/brin-2v-tracial-collapse.md), hence not sofic. The written proof is complete. It uses no preprint from 2026 and no property (T). From outside it uses that 2V is simple and has a finite description (Brin), Sion's minimax theorem, and standard facts on matrices. After earlier internal checks, one AI agent who had been told nobody's opinion [read it line by line](../research-reviews/brin-2v-tracial-collapse-proof.md) and found it correct. That agent saw one internal audit file with a verdict after its first full pass, and did not use it. No outside expert has checked the proof, and there is no finished Lean proof. Others announced groups that are not hyperlinear earlier this autumn; they are named in the first table.
- For n at least 4, the group of n by n whole-number matrices with determinant 1 is [not stable](../research/sln-z-not-matricially-stable-for-n-at-least-4.md) in the MF sense: some of its near-copies are not close to any exact copy. Only 4 and 5 may be new. Bader, Lubotzky, Sauer and Weinberger proved it for n at least 16. The cases 6 to 15 follow from a theorem of Dadarlat with computations by Brown and by Elbaz-Vincent, Gangl and Soulé. Our proof also uses a theorem of Weinberger, Wu and Yu.
- A [large family of groups](../research/subexponential-activity-rn-groups-are-sofic.md) that enlarge Thompson's V by symmetries of an infinite tree is sofic, if those symmetries do little deep in the tree. It includes Röver's group, which is simple and has a finite description. The proof builds on the random models that Chaudkhari, Juschenko and Muliarchyk used for V.
- A [pattern of two subgroups](../research/branching-kazhdan-pairs-are-not-mf.md) rules out MF. They commute with each other, neither commutes within itself, and both have property (T). Without property (T) the pattern [can occur in an MF group](../research/branching-pair-hypotheses-are-sharp.md). A [second version](../research/branching-kazhdan-pairs-are-not-hyperlinear.md), which asks slightly more of the pattern, rules out hyperlinear; it relies on Liu's theorem.
- Take the loops on a closed surface with at least two holes. This group is [stable](../research/surface-groups-are-flexibly-hs-stable.md) for unitary matrices with the averaged error: every near-copy is close to an exact copy, after adding a few dimensions. Lazarovich, Levit and Minsky had proved the same for permutations.
- [At least one of these is true](../research/sl3z-nonsofic-action-or-fp-sofic-non-rf-kazhdan.md), and we do not know which. Either the group of 3 by 3 whole-number matrices with determinant 1 has a volume-preserving action that is not sofic. Or some sofic group with property (T) and a finite description has an element that no finite quotient shows, which would answer a question of Alekseev and Thom. This uses a theorem of Hill from 2019 and no preprint from 2026.
- If two groups are weakly sofic, so is their [free product](../research/weak-soficity-passes-to-free-products.md), the group in which elements of the two never interact. The same holds for [graph products](../research/every-weakly-sofic-group-is-in-class-s.md), where chosen pairs of groups commute. Alekseev and Bradford conjectured both in January 2026, and we found no earlier proof. Proved here, checked by agents, no human referee; it depends on the classification of finite simple groups.
- Building a larger group from sofic ones can destroy soficity. Let a sofic group act on a finitely generated solvable group (one built from commutative groups in finitely many steps), and combine the two. The result [need not be sofic](../research/fg-solvable-kernel-split-extension-can-be-nonsofic.md), if the unrefereed [preprint](https://arxiv.org/abs/2612.02968) of Burton and Juschenko is right. A [table](../research/artifacts/approximation-permanence-table-2026-12-15.md) lists which constructions are safe, which are not, and which are open.
- [All permutations of the whole numbers](../research/big-groups-have-no-maps-to-hyperlinear-groups.md), and several other very large groups, have no nontrivial map to a hyperlinear group.
- Every finitely generated group of matrices over a field sits inside a [finitely described simple group](../research/finitely-generated-linear-groups-satisfy-boone-higman.md). We may not be the first.

## The main questions still open

1. Is there a group that is [not weakly sofic](../research/non-weakly-sofic-group-exists.md)? This now [comes down to](../research/non-weakly-sofic-iff-no-large-char-rank-models.md) one question: is there a group that cannot be copied by matrices over finite number systems whose [characteristic grows without limit](../research/non-large-characteristic-linear-sofic-group-exists.md)? We know of no announced answer. AI agents reviewed this reduction on 15 December 2026; they found one gap, which is repaired. It rests on published theorems and on the preprint of Mghirbi and Douglas.
2. Is there a [linear sofic group that is not sofic](../research/linear-sofic-nonsofic-group.md)?
3. Is there a [hyperbolic group that is not hyperlinear](../research/nonhyperlinear-hyperbolic-group.md)?
4. Are these groups sofic: [Higman's group](../research/higman-group-is-sofic.md) on four generators, [Deligne's triple cover](../research/deligne-triple-cover-is-sofic.md) of a group of 4 by 4 whole-number matrices, and the lattices of [Radu](../research/radu-bmw-lattice-sofic.md) and [Wise](../research/wise-lattice-is-sofic.md), which act on a product of two trees? [Some comparable lattices](../research/non-rf-irreducible-tree-lattice-is-sofic.md) are sofic (our agents, December 2026; we found no paper that says so). For size 10 by 10 and up, covers like Deligne's are [not sofic](../research/thom-deligne-extensions-nonsofic-in-genus-at-least-5.md) if Thom's preprint is right.
5. Is the group of 3 by 3 whole-number matrices with determinant 1 [stable](../research/sl3z-is-flexibly-permutation-stable.md) for permutations, meaning that every near-copy is close to an exact copy, after adding a few points? For size 6 and up the answer is [yes](../research/thom-sl-and-sp-over-z-flexibly-p-stable.md) if Thom's preprint is right. It announces sizes 4 and 5 without proof. If it holds for size 3, we get a [new nonsofic group](../research/sl3z-thin-free-double-nonsofic-if-sl3z-flexibly-stable.md).
