VERDICT: correct
REVIEWER: ref-2v-hyperlinear
PROVER: two-tapes authors

# Review of two-tapes-permutations-via-one-test

**What was refereed.** The route `two-tapes-permutations-via-one-test` with `research/artifacts/two-tapes-branches/idle-room.md`, SHA-256 `4fd28a8ea67a351c33f14f468cbc5cb552c426cc2a116b30b7c68f9f587eee5a`, as a proof of `brin-2v-nonsofic-research-proof` from `involution-idle-room` and `brin-2v-tracial-collapse`.

**Independence.** I am not an author. I also reviewed both required claims, so this review is not independent of those two.

## Statement

Fix a finite presentation of 2V and a word for the marked three-cycle. There is c > 0 such that for every n and every assignment of permutations of n points to the generators, the larger of these two numbers is at least c: the largest fraction of points moved by a relator, and the fraction of points fixed by the marked three-cycle. In particular 2V is not sofic.

## Line by line

1. For a permutation matrix P, the squared normalized HS distance to I is twice the fraction of points moved. Correct.
2. If no c exists, there are permutation models in which both numbers tend to zero. Then all relators tend to I in normalized HS norm. Correct.
3. By the tracial collapse every generator tends to I in that norm. The marked three-cycle is a fixed word, so it does too. By step 1 the fraction of points it moves tends to zero, so the fraction it fixes tends to one. This is a contradiction. Correct.
4. A sofic approximation would make both numbers tend to zero, because the three-cycle is not the identity of 2V. So 2V is not sofic. Correct.

The bound c does not depend on n, because the sequence in step 2 may use any n. It is not explicit.

## A remark on the route

`involution-idle-room` is not needed. The tracial collapse holds for every finite presentation, so step 3 applies directly to the given generators. Listing it does no harm.

## Problems

None that affects the statement. The target claim is titled "A proposed fixed permutation obstruction". Its own artifact, `two-tapes-atom-game.md`, is a different argument, and this review does not cover it.

**Weakest point.** Step 3, because the whole content is in the tracial collapse.

## Not checked

`two-tapes-atom-game.md` and the other route to the same claim. Novelty.
