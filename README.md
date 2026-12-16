# Higman-type groups on five or more generators are sofic

For `k ≥ 5` and `m ≥ 2` this package proves in Lean that the group

    ⟨ a_1, …, a_k | a_i⁻¹ a_(i+1) a_i = a_(i+1)^m,  i modulo k ⟩

is sofic, and so is its extension by the rotation `a_i ↦ a_(i+1)`. For `m = 2` these are Higman's
groups with `k` generators. A group is *sofic* if every finite part of its multiplication table can be
imitated, up to a small proportion of errors, by permutations of a finite set in which every nontrivial
element moves almost all points.

## The question

M. Kassabov, V. Kuperberg and T. Riley, *Soficity and variations on Higman's group*, J. Comb.
Algebra 3 (2019), no. 1, 41–70, arXiv:1712.07191v1, Section 6.3, page 21:

> We do not know whether Hig_k(BS(1,m)) is sofic for k ≥ 4.

The theorem answers this for all `k ≥ 5` and `m ≥ 2`. **The case `k = 4`, which contains Higman's own
group, stays open.** The sentence is a remark in the paper, not a numbered problem.

Searches on 15 December 2026 (arXiv abstracts with both "Higman" and "sofic", the papers that cite the
source according to Semantic Scholar, and the web) found no earlier proof. Searches can miss work, and no claim of priority is made.

## The statement

[`HigmanSofic/Challenge.lean`](HigmanSofic/Challenge.lean) states the theorem using only Mathlib and the
definitions in that file. Its header explains how they match the paper.

## The proof

The proof writes down finite sets with permutations `a_1, …, a_k`, one set for each `n`. On these sets each
relator fixes almost every point, and each word that is nontrivial in the group moves almost every
point, as `n` grows. It uses finite sets, free groups and counting. Put `K = m^n`.

1. **The odometer** (`Odometer.lean`, `BaseChain.lean`). Take a circle of `K` places with a digit from
   `0` to `m - 1` at each place, and a marked place. One generator moves the mark by one place. The other
   adds one to the number written in the `n` digits after the mark and drops the last carry. These two
   permutations satisfy `b⁻¹ a b = a^m` except where many digits are full, which is rare.
2. **Stacking** (`Stack.lean`). Two such systems with a common generator are combined into one: attach to
   each point of the first system a function with values in the second, and let the second system act on
   the value that the point sees.
3. **Covers** (`Words.lean`, `Cover.lean`, `CoverChain.lean`, `CoverMoves.lean`). To separate words, add
   a coordinate that records the path of a point as a word in a free group. A reduced word of length at
   most `n` is detected by permutations of `n + 1` points.
4. **Chains** (`ChainStep.lean`). Steps 1 to 3 give models for the chains
   `⟨ b_0, …, b_l | b_i⁻¹ b_(i+1) b_i = b_(i+1)^m ⟩` of every length.
5. **Two sides** (`Lamplighter.lean`, `Separate.lean`, `ShortSide.lean`, `LongSide.lean`). Cut the cycle at
   `a_1` and `a_3`. On the side `a_1, a_2, a_3` and on the side `a_3, …, a_k, a_1` build models in which
   `a_1` and `a_3` move every point like a lamplighter on a circle of `K` lamps: one generator walks, the
   other turns the lamp at the current place. The long side needs `k ≥ 5`.
6. **Gluing** (`Compare.lean`, `Glue.lean`). Because of step 5, `a_1` and `a_3` have the same stabilizers at
   all points of both sides. So the two sets become isomorphic for these two generators after multiplying
   each by a finite set, and all generators act on one set. One more cover separates all words.
7. **The rotation** (`Approximation.lean`, `Solution.lean`). Use `k` copies of the final sets, and let the
   rotation go from one copy to the next.

## Checking it

`comparator-higman-five.json` names the compared theorem. The workflow `Palomar package` builds the package,
prints the axioms of the theorem (only `propext`, `Classical.choice` and `Quot.sound` are allowed) and runs the
complete Palomar preflight. `HigmanSofic/ModelTests.lean` tries the definitions on known examples and is not part
of the statement.

## How it was made

Claude (Anthropic), working as Claude Code agents under the author's direction, found the argument and wrote the
Lean proof and all text, this file included. A first proof, by a theorem on amalgams with amenable quotients, covers
more general exponents; cutting the cycle at `a_1` and `a_3`, and a wreath product with `a_3` as its lamps,
come from it. Both proofs are in the repository
[SauersML/group-approximation](https://github.com/SauersML/group-approximation). Two separate AI agents checked the
written version of the proof given here, and a third compared the formal statement with the paper. No human expert has
reviewed this work.

Released under the Apache License 2.0; see [`LICENSE`](LICENSE).
