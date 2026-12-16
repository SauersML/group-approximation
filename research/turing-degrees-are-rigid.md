---
rg: 2
id: turing-degrees-are-rigid
kind: claim
title: "The ordering of the Turing degrees has no automorphism except the identity (OpenAI)"
distinct_from:
  turing-degrees-contain-continuum-antichains: that finds many incomparable degrees; this says that the whole order has no symmetry.
---
**ESTABLISHED (literature import)** by `turing-degrees-are-rigid-via-openai`. The theorem is due to
OpenAI, [*Rigidity of the Turing degrees*](https://github.com/openai/math/tree/main/preprints/Rigidity-of-the-Turing-degrees-September-24-2026), 24 September 2026.

**In plain words.** Order all infinite yes-no lists by how hard they are: `A` lies below `B` if a computer that can look things
up in `B` can work out `A`. This order has no symmetry at all. So the place of a degree in the order already tells which one it is.

**Statement.** Every order automorphism of the full structure of Turing degrees (of subsets of the natural numbers, with Turing
reducibility) is the identity. Consequence (their Corollary 5.1, with a theorem of Slaman and Woodin): the ordering is
biinterpretable, without parameters, with full second-order arithmetic.

**History, as told in the paper.** Slaman and Woodin had shown that every automorphism fixes all degrees above the second jump
of the computable degree, and that there are only countably many automorphisms. Their representation theorem, from an unpublished
manuscript of 2005 and also in an account by Slaman, is the external input of the proof.

**What it gives us.** By `every-turing-degree-is-a-simple-kazhdan-lef-word-problem` every Turing degree is the degree of the
word problem of a finitely generated simple Kazhdan LEF group. So if these groups are ordered by the difficulty of their word
problems, and groups of equal difficulty are identified, the result is the same order, and it has no symmetry either.

**Not said.** Nothing about other degree structures, such as the degrees of recursively enumerable sets alone, the enumeration degrees or the many-one degrees.
