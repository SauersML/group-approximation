---
rg: 2
id: word-problem-of-orthomodular-lattices-is-undecidable
kind: claim
title: "No algorithm decides whether an identity holds in all orthomodular lattices (Higuchi)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Joaquim Reizi Higuchi, [*The free word problem for orthomodular lattices is undecidable*](https://arxiv.org/abs/2612.25060), arXiv 2612.25060v1, 13 December 2026, Theorems 1.1 and 1.2.

**Statement.** An orthomodular lattice is a bounded lattice with an order-reversing involution `x -> x'` such that `x` and `x'` are complements and `x <= y` implies `x v (y ^ x') = y`.
1. No algorithm decides whether an equation between two terms in sixty fixed variables holds in every orthomodular lattice. More strongly, no algorithm that halts on all such equations accepts those that hold in every orthomodular lattice and rejects those that fail in a finite one of height exactly four.
2. For every finitely presented group `G` there is an effective map that sends a word `w` in the generators to one equation in at most sixty variables. The equation holds in all orthomodular lattices if and only if `w = 1` in `G`. It holds in all finite orthomodular lattices if and only if `w` is trivial in every finite quotient of `G`.

**The question it answers.** Problem 3 of Harding and Wang: is the free word problem for orthomodular lattices solvable? The answer is no. The proof of part 1 uses no undecidability theorem about groups.

**What it gives us.** Part 2 turns the word problem of a finitely presented group, and the question which elements survive in finite quotients, into questions about equations in lattices. For a finitely presented group that is not residually finite, a nontrivial word that dies in all finite quotients gives an equation that holds in all finite orthomodular lattices and fails in an infinite one.
