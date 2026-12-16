---
rg: 2
id: one-simple-host-iff-contained-in-a-decidable-list
kind: claim
title: "A class of finitely generated groups fits into one finitely presented simple group iff it is contained in a decidable list, and a countable simple group collects all finitely generated groups with solvable word problem"
distinct_from:
  common-decidable-hosts-iff-uniform-word-problem: that is for recursively enumerable classes of finite presentations; this is for arbitrary classes of finitely generated groups, and adds the order on simple groups and the limit group.
  no-universal-finitely-presented-simple-group: that says that the order has no top element; this uses it to describe the order further.
---

**ESTABLISHED (2026-12-16)** by `one-simple-host-iff-contained-in-a-decidable-list-proof`, from OpenAI's proof of the
Boone--Higman conjecture (`boone-higman-conjecture`). Once that theorem is known the argument is short. Part 1 is the
unrestricted form of `common-decidable-hosts-iff-uniform-word-problem` and goes back to Boone, Rogers and Miller. With
"finitely presented with solvable word problem" in place of "finitely presented simple" it needs only Clapham's embedding
theorem (`clapham-fp-embedding-preserves-word-problem`). We claim no priority.

A **decidable list** is a sequence `G_1, G_2, …` of groups with finite generating tuples of computable lengths, and one
algorithm that decides, for an index `i` and a word `w`, whether `w = 1` in `G_i`.

**1. The list principle.** For a set `𝒞` of finitely generated groups the following are equivalent.

- (a) One finitely presented simple group contains a copy of every group in `𝒞`.
- (b) One finitely generated group with solvable word problem contains a copy of every group in `𝒞`.
- (c) Every group in `𝒞` is isomorphic to a member of one decidable list.

The list in (c) may contain other groups too, and nobody has to know which members belong to `𝒞`.

**2. The order.** For finitely presented simple groups write `S ≤ T` if `S` embeds in `T`; this is a preorder. Every
decidable list of finitely presented simple groups has an upper bound. In particular any two such groups have one. For every
`S` there is a `T` with `S ≤ T` and not `T ≤ S`. So there is no maximal element.

**3. The limit.** There is a chain `S_1 ≤ S_2 ≤ …` of finitely presented simple groups such that every finitely presented
simple group embeds in some `S_n`. Its union `S_∞`, along chosen embeddings, is a countable simple group. The finitely
generated subgroups of `S_∞` are, up to isomorphism, exactly the finitely generated groups with solvable word problem. The
group `S_∞` itself has unsolvable word problem for every way of listing a generating set.
