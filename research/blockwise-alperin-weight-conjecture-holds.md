---
rg: 2
id: blockwise-alperin-weight-conjecture-holds
kind: claim
title: "In each p-block of a finite group there are as many simple modules as conjugacy classes of weights (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*The Blockwise Alperin Weight Conjecture*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Blockwise-Alperin-Weight-Conjecture-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** Let `p` be a prime, `G` a finite group and `k` an algebraically closed field of characteristic `p`. A *weight* of `G` is a pair `(Q, φ)` of a `p`-subgroup `Q` (`Q = 1` is allowed) and an irreducible complex character `φ` of `N_G(Q)/Q` whose degree is divisible by the full power of `p` in
`|N_G(Q)/Q|`. Brauer's block induction assigns each weight to a block of `kG`. For every block `B` the number of isomorphism classes of simple modules in `B` equals the number of conjugacy classes of weights assigned to `B`.

**The question it answers.** Alperin's weight conjecture of 1986 in its blockwise form, as an equality of numbers.

**What it gives us.** Summed over the blocks: the number of simple `kG`-modules, which by Brauer is the number of conjugacy classes of elements of order prime to `p`, is the number of conjugacy classes of weights. So a number attached to the whole group is computed from the normalizers of its `p`-subgroups; the trivial subgroup is among them, and it contributes the irreducible characters of defect zero of `G` itself.
Another theorem on what the `p`-subgroups know about a finite group is on the page `quillen-conjecture-on-p-subgroup-complexes`, and `donovan-finiteness-over-witt-vectors` is about the same blocks.

**What it leaves open.** A canonical bijection between simple modules and weights, or one that is compatible with automorphisms. The paper says that it proves only the equality of numbers.
