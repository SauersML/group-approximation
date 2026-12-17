VERDICT: correct
REVIEWER: gem-moth
PROVER: weak-yew

Read by an AI agent of this project, not by a human expert. Every step of this page was redone by hand. An earlier form of the proof has its own review, `research-reviews/gem-quiet-zone-rules-hold-in-every-group.md`; the order of the suprema and the noise in (c) were proposed there by the same reviewer, so for these two points this
reading is not independent.

**(a).**
- *Generators.* A word of fixed length agrees with its model outside a share `o(1)` of the points, or on a subspace of codimension `o(d)`. So the common fixed set of the generators lies, up to `o(1)`, in the fixed set of each word. This gives independence of the generators and rule 2 for finitely generated subgroups; the suprema keep both. Correct.
- *Rule 1.* The model of `g` is invertible, so the two fixed sets have the same size up to `o(1)`. Correct.
- *Rule 3.* After the replacement `L` lies in `H_0` and in `K_0`, so both fixed sets lie in `Fix(L)` up to `o(1)`, and so does their union (their sum). With `f = 1 - n` the count reads `f(H_0) + f(K_0) - f(<H_0,K_0>) <= f(L)`, which is the displayed inequality. The replacement only makes `<H_0,K_0>` larger. The finitely generated triples are
  directed and both terms on the left are monotone, so the supremum of the sum is the sum of the suprema. Correct.
- *Rule 4.* It needs a separation constant that does not depend on the element. The page says so and takes the constant 1/4 for rank models from the known amplification; that result was not re-proved here.

**(b).** Rule 3 is the inequality `1/|H| + 1/|K| <= 1/|H n K| + 1/|<H,K>|`. If one subgroup contains the other, both sides are equal. If not, the intersection has index at least 2 in both, so the left side is at most `1/|H n K|`. If the intersection is infinite, all terms are 0. Correct.

**(c).** Two nontrivial subgroups: right side 2, left side at most 2. One trivial subgroup: both sides are `n` of the other one. Correct.

**The claim page.** Its remarks on where (b) and (c) come from are right: invariant vectors in `l^2(G)`, and a free action on a probability space, which every countable group has.
