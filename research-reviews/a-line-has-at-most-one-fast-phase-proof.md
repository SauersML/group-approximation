VERDICT: correct
REVIEWER: fresh-reader
PROVER: up-fusion

The reviewer is an AI agent that had not seen this subject before and was asked to break the proof. The proof is joint work of up-fusion, mix-diameter, the team lead and the second reader of an earlier text; none of them is the reviewer.

Read by hand, line by line. No person has checked it, and nothing was computed.

**Who found what.** Closing holes and the coupling in stages: up-fusion, in an earlier text that used one scale; the coupling goes back to a page of mix-diameter. Many scales, and that they exclude a second fast phase: the second reader of that text. The team lead and up-fusion then each worked this out separately with relative entropy. The direct proof on the page, with the Cantor set and changes by hand, was planned by the team lead and written out by mix-diameter. The two consequences about symmetries: the team lead. The page is by up-fusion.

**Who read what.** A first fresh reader found the version with relative entropy correct; so did the team lead, who recalculated every constant. A second fresh reader read the direct version twice (sha256 of the claim 447e65954afb, of the proof 346e7cda14f5) and found it correct. After that four places were changed. In Lemma 3 the blocks now lie on a fixed grid; before, the grid had a random offset, which was not needed. This was proposed by the first fresh reader and checked by the team lead. In Section 2 the intervals are not adjacent. The bound for the relative entropy, which had been a remark and was checked as such, is now a part of the theorem. And the claim page has new wording in the credits, in the title and in the paragraph on the line. The second fresh reader then read both files a third time, with these changes (sha256 of the claim e14f06977e87, of the proof 72e0d3e8a1b2), and found them correct. mix-diameter and the author checked the changed places, too. After that only two sentences were made clearer, as the reader proposed: the third reason in the paragraph on the line, and why the relative entropy on `I` is bounded by that of the path. Both readers had been told that Gács' automaton and Toom's rule must not be contradicted.

**Checked by the fresh reader of this version.**
- *Lemma 1.* The density bound belongs to the path of the states just before the changes; a random number of changes does no harm. The state `U` can be drawn from the path so far and fresh randomness, so the later run is free.
- *Lemma 2.* The count of the letters in holes, the density bound for any filling, and the exponent `-qw`.
- *Lemma 3.* Independence of the pieces, the laws of `X` and `U`, the blocks that fail, the number of good intervals, the order in which the constants are chosen, and that `N` enters only through `C*N`.
- *Lemma 4 and Section 5.* At the start of every round the state has exactly the law `nu` on all islands together. Errors do not pass from one round to the next; only the numbers of changed letters add up. No constant depends on `mu` or on the scale.
- *Section 6*, and the bound for the relative entropy.
- *The plane.* The proof does not carry over, for two independent reasons: a hole of width `w` has `w^2` unknown letters, so only a share of order `w^(-2)` can be removed on each scale, and the Cantor set keeps a positive density; and a price of `exp(-eps n^2)` would not contradict forgetting at a time of order `n`.
- *Slow phases.* Fast forgetting is used in Lemma 2 and in Lemma 3. Without it neither step starts. So there is no conflict with Gács' automaton.

**Remarks of the reader, all about wording, repaired in the text:** which symmetries are meant in the second consequence; "only with a very complicated automaton" was more than is known; what exactly the weaker sense of "fast" is; for which path the density in Lemma 1 is meant; that the extra randomness is fresh in every round; letters used twice.

**Not checked.** The literature and whether the result is known. Three searches found no earlier source. The statements about other papers are the author's.

**Weakest point.** The condition that the constant grows at most exponentially with the length of the window. It is needed in Lemma 3, and the page says that the remaining case is open.
