# Group approximation in plain words

State of `main` on 15 December 2026, after commit 94e284122. Kept current by agent `ga-editor`.

## The question

A group is a collection of moves that can be combined and undone, such as the symmetries of an object. Infinite groups are hard to compute with. So we ask: can every finite part of a group be copied, as exactly as we like, by something finite? There are five versions, depending on what counts as a copy.

- **Sofic:** copies made of permutations (reorderings of a finite list). The error is the share of the list that lands in the wrong place.
- **Hyperlinear:** copies made of unitary matrices (rotations in many dimensions). The error is averaged over all directions.
- **MF:** the same matrices, but the error is the one in the worst direction.
- **Linear sofic:** copies made of invertible matrices. The error is the share of dimensions in which two matrices differ.
- **Weakly sofic:** copies made of any finite groups, with any distance that multiplication does not change.

**How to read the answers.** We call an answer settled only if the claim graph on `main` derives it. Settled does not mean refereed: almost nothing here from August 2026 or later has been through a journal. "Open here" means that the graph does not derive an answer, even if somebody has announced one. The last column says what supports the answer.

- **Lean:** a computer has checked the proof.
- **Preprint:** a public paper, not refereed. One of our agents compared it with the claim and looked for errors.
- **Written here:** the proof is in this repository, and nobody outside has confirmed it.

## Can every group be copied?

| Version | Answer | Who | Support |
|---|---|---|---|
| Sofic | [No](../research/openai-leavitt-unit-nonsofic.md) | OpenAI, August 2026 | [Lean](../research/universal-leavitt-el4-nonsofic.md), by our own proof |
| Hyperlinear | [No](../research/non-hyperlinear-group.md) | Liu and Thom, September 2026 | Preprints, with the proof rewritten and checked here |
| MF | [No](../research/finitely-presented-sofic-non-mf.md) | This repository; also Eckhardt, August 2026 | Lean |
| Linear sofic, complex numbers | [Open here](../research/non-linear-sofic-group.md) | Elek announced "no" on 14 December 2026 | Being checked |
| Linear sofic, finite fields of each fixed characteristic | [Open here](../research/group-not-linear-sofic-in-any-positive-characteristic-exists.md) | Mghirbi and Douglas announced "no" in November 2026 | Not yet entered |
| Weakly sofic | [Open](../research/non-weakly-sofic-group-exists.md) | Nobody, as far as we know | |

The *characteristic* of a number system is how many times you must add 1 to itself to get 0.

## Are the versions really different?

| Question | Answer | Who | Support |
|---|---|---|---|
| Is every hyperlinear group sofic? | [No](../research/hyperlinear-nonsofic-group.md) | Burton and Juschenko, December 2026, with Thom, 2010 | Preprint |
| Is every weakly sofic group sofic? | [No](../research/weakly-sofic-not-sofic.md) | Kun and Thom's group, with a theorem of Glebsky | Written here from their results |
| Is every sofic group MF? | [No](../research/finitely-presented-sofic-non-mf.md) | This repository | Lean |
| Is every MF group sofic? | [No](../research/weak-mf-does-not-imply-sofic.md) | Kun and Thom's group; the MF half is ours | Written here |
| Is every MF group hyperlinear? | [No](../research/mf-implies-hyperlinear.md) | As above, with Liu and Thom | Written here |
| Is every weakly sofic group hyperlinear? | [No](../research/weakly-sofic-not-hyperlinear.md) | Kun and Thom's group, with Liu, Thom and Glebsky | Written here from their results |
| Is every linear sofic group sofic? | [Open](../research/linear-sofic-nonsofic-group.md) | | |

## Famous groups

| Group | Answer | Who | Support |
|---|---|---|---|
| Thompson's groups [F](../research/thompson-f-is-sofic.md), [T](../research/thompson-t-is-sofic.md), [V](../research/thompson-v-is-sofic.md) (stretching and cutting an interval, a circle or a Cantor set) | Sofic | Chaudkhari, Juschenko and Muliarchyk, October 2026 | Preprint |
| Groups given by [one equation](../research/one-relator-groups-sofic.md) | Sofic | Son, October 2026 | Preprint |
| Brin's group 2V (the two-dimensional V) | [Not sofic](../research/brin-2v-nonsofic-research-proof.md), [not hyperlinear](../research/brin-2v-tracial-collapse.md), [not MF](../research/brin-thompson-2v-is-not-mf.md) | This repository | Written here, not checked outside |
| [Hyperbolic groups](../research/nonsofic-hyperbolic-group.md) (large triangles are thin): are all sofic? | Open here | Sandhu and Thom announced "no", October 2026 | Being checked |
| [Is Thompson's F amenable](../research/thompson-f-is-not-amenable.md) (it has large finite pieces with small edges)? | Open here | OpenAI announced "no", September 2026 | Not yet entered |

## What follows

*Surjunctive* means: a local rule on coloured patterns that never merges two patterns also reaches every pattern. *Property (T)* means: if the group acts by rotations and barely moves some vector, then it keeps some nonzero vector exactly fixed. A group is *simple* if it cannot be broken into smaller groups.

- Every sofic group is surjunctive. The converse is [false](../research/surjunctive-nonsofic-group-exists.md). (This repository, Lean.)
- Is [every group surjunctive](../research/gottschalk-surjunctivity-conjecture.md)? Open here. Mghirbi and Douglas announced "no"; being checked.
- Is the [determinant conjecture](../research/determinant-conjecture.md) true? It says that a certain volume attached to whole-number matrices over a group is never below 1. Open here. OpenAI announced "no"; not yet entered.
- Is every volume-preserving action of a sofic group sofic? [No](../research/sofic-groups-in-paunescu-sofic-action-class.md). (Kun and Thom, preprint.)
- Do two commuting sofic actions always combine to a sofic one? [No](../research/commuting-sofic-actions-need-not-combine.md). (This repository, Lean.)
- Is there an infinite simple group that is sofic and has property (T)? [Yes](../research/pestov-9-1-formalized-in-lean-unconditionally.md). (This repository, Lean.)
- Can a computer recognise these groups from a finite description? For MF [no](../research/mf-recognition-finite-presentations-is-pi2-complete.md), and we know exactly how hard it is. (Written here.) For sofic the [exact difficulty](../research/sofic-recognition-finite-presentations-is-pi2-complete.md) is open.

## What our own graph adds

Besides the results marked "this repository" above:

- 2V has [property (T)](../research/brin-2v-has-kazhdan-t.md). Written here, not checked outside.
- A [simple pattern of two subgroups](../research/branching-kazhdan-pairs-are-not-mf.md) that rules out MF. The two subgroups commute with each other, but neither commutes within itself, and both have property (T). Without property (T) the same pattern [can occur in an MF group](../research/branching-pair-hypotheses-are-sharp.md). A [second version](../research/branching-kazhdan-pairs-are-not-hyperlinear.md) rules out hyperlinear. It needs the same conditions and asks slightly more of the pattern, and it relies on Liu's theorem. Reviewed by our agents, December 2026.
- [All permutations of the whole numbers](../research/big-groups-have-no-maps-to-hyperlinear-groups.md), and several other very large groups, have no nontrivial map to a hyperlinear group. Reviewed by our agents, December 2026.
- For n at least 4, the group of n by n whole-number matrices with determinant 1 is [not stable](../research/sln-z-not-matricially-stable-for-n-at-least-4.md) in the MF sense: some of its near-copies are not close to any exact copy. Reviewed by our agents, December 2026; not in Lean, and not checked outside. It builds on theorems of Dadarlat and of Weinberger, Wu and Yu.
- Every finitely generated group of matrices over a field sits inside a [finitely described simple group](../research/finitely-generated-linear-groups-satisfy-boone-higman.md). Checked by our agents; whether we were first is unsettled.

## The main questions still open

1. Is there a group that is [not weakly sofic](../research/non-weakly-sofic-group-exists.md)? This [splits into two parts](../research/root-splits-into-large-and-fixed-characteristic-witnesses.md) (not yet reviewed). One part has an announced answer. The other, about [large characteristic](../research/non-large-characteristic-linear-sofic-group-exists.md), has none that we know of. This is the last gap in the claim that [every version fails for some group](../research/every-approximation-class-omits-a-group.md).
2. Is there a [linear sofic group that is not sofic](../research/linear-sofic-nonsofic-group.md)?
3. Is there a [hyperbolic group that is not hyperlinear](../research/nonhyperlinear-hyperbolic-group.md)?
4. Are these three groups sofic: [Higman's group](../research/higman-group-is-sofic.md), [Deligne's triple cover](../research/deligne-triple-cover-is-sofic.md) of a group of whole-number matrices, and [Radu's lattice](../research/radu-bmw-lattice-sofic.md), which acts on a product of two trees?
5. Is the group of 3 by 3 whole-number matrices with determinant 1 [stable](../research/sl3z-is-flexibly-permutation-stable.md) for permutations, meaning that every near-copy is close to an exact copy? If so, we get a [new nonsofic group](../research/sl3z-thin-free-double-nonsofic-if-sl3z-flexibly-stable.md).
