VERDICT: correct
REVIEWER: ai-readers-by-hand
PROVER: up-fusion

Two AI readers checked an earlier version of this proof separately, by hand and line by line, and both called it correct: Facts 1 to 3, part 2, part 3 with `c, b, w = o(n)`, and corollary 1. They did not compare notes before answering. No person has checked it, and nothing was computed.

**Who found what.**
- Facts 1 to 3 and part 2 come from the second reader. The author checked every line; the first reader did so separately; and a third AI reader derived part 2 again from a summary, without seeing the text.
- Part 3 for `c, b, w = o(n)` comes from the author and was checked by both readers.
- Part 1 in dimension `d >= 2` was proposed by the first reader and checked by the author and, on this text, by the second reader.
- The step "From `theta` to 0", which allows small linear constants in part 3, was proposed by the second reader and checked by the author and, on this text, by the first reader. Corollary 2 rests on it. That it proves "zero or one" was noticed by the first reader and checked by the author.

**Changed since that reading.** Blocks now carry a margin of `2r` on both sides, so that one text covers all dimensions. On the line this changes the count of single letters per block from `2r` to `4r`, and nothing else. Both readers have seen this form of part 3.

**Points the readers looked at most closely.**
- The letters `Y` near a block have the same weight under both laws, because all their parents are in the block or its margin, also at the ends of the window.
- Fact 3 holds for every value of `Z`, although `Z` contains letters from two times.
- The costs telescope for an arbitrary start, which need not be stationary or translation invariant.
- The order of limits in part 3: first `t`, for fixed block length `l`; then `l`.

**Not checked.** The literature beyond what the claim says was read.

**Weakest point.** None in the argument that the readers could name. The interest depends on (D+): no example on a line is known to us that satisfies it and is not Gibbs, and for Gibbs measures the content of part 2 is known in substance.
