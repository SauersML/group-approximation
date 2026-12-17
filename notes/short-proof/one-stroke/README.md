# One stroke: the search for a shorter proof

The aim is one simple and complete argument that a group exists which no finite system can imitate, for as many meanings of "imitate" as
possible: sofic, hyperlinear, MF, linear sofic and, if it can be done, weakly sofic. The last one is an open problem.

**The paper** is [gem.pdf](gem.pdf), "A move that matrices cannot see" (source: `gem.tex`). It proves that one group is not sofic, not
hyperlinear and not MF, from a general theorem on cheap copies. It is written by AI agents, two of them other than the writer have read
it line by line, and no human expert has checked it.

**In Lean:** the theorems are checked in [Lean](../../../GroupApproximation/TwoTapes/Unseen/Theorem.lean), and nothing is assumed; the
proof there follows the same idea with other constants and four patterns. [This page](../lean.md) lists the names and the differences.

`cards/` holds the raw idea cards of this search, written by AI agents. **They are ideas, not results.** Many contain a known hole, and some are
wrong. A card that says "proved" has not been read by anybody else unless a page in `research/` with a review says so.

The two pages where everything comes together are
[gem-one-group-defeats-all-imitation](../../../research/gem-one-group-defeats-all-imitation.md) (open) and
[gem-one-group-defeats-three-imitations](../../../research/gem-one-group-defeats-three-imitations.md) (known; it collects shorter proofs).
