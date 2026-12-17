VERDICT: correct
REVIEWER: gem-moth
PROVER: weak-yew

Read by an AI agent of this project, not by a human expert. Both arguments were redone by hand.

**(a) for finitely generated subgroups.** A word in the generators agrees with its model outside a share `o(1)` of the points, or outside a subspace of codimension `o(d)`. So the common fixed set of the generators is, up to `o(1)`, contained in the fixed set of each word. This gives independence of the generators, rule 2, and
`Fix(H) + Fix(K)` inside `Fix(L)` up to `o(1)` for finitely generated `L` in the intersection. The count of a union, or of a sum of two subspaces, gives `n(<H,K>) + n(L) <= n(H) + n(K)`. Rule 1 and rule 4 are clear, given a separation constant that does not depend on the element. For sofic models it can be taken close to 1, for
rank models as `1/4` by the known amplification.

**(a) for all subgroups, when the intersection is not finitely generated.** This is the place that the author asked about. It is right, and the order of the suprema can be made explicit. Let `H_0, K_0, L` be finitely generated subgroups of `H`, `K` and `H n K`. Replace `H_0` by `<H_0, L>` and `K_0` by `<K_0, L>`. These are still finitely generated
subgroups of `H` and `K`, and now `L` lies in their intersection. So `n(<H_0,K_0>) + n(L) <= n(H) + n(K)`. Every finitely generated subgroup of `<H,K>` lies in some `<H_0,K_0>`. As everything grows with `H_0`, `K_0` and `L`, both suprema can be taken at the same time. This gives rule 3.

**(b).** If neither of `H`, `K` contains the other, the intersection has index at least 2 in both, also when one of them is infinite, so `1/|H| <= 1/(2|H n K|)` and the same for `K`. If one contains the other, both sides of rule 3 are equal. Correct.

**A remark that explains (b).** For finite `H` the number `1/|H|` is the von Neumann dimension of the `H`-invariant vectors in `l^2(G)`, and for infinite `H` there are none. So the noise in (b) is what the regular representation of `G` gives, with infinite matrices that have a trace. Hence every further rule that follows from properties of
this dimension also holds for `1 - 1/|H|` in every group. A fifth rule that excludes a group has to use that the number of points, or the dimension, is finite.

**An even simpler noise.** `n(1) = 0` and `n(H) = 1` for all other `H` satisfies rules 1 to 4 in every group, with `c = 1`. Rule 3: if both subgroups are not trivial, the right side is 2 and the left side is at most 2; if one is trivial, both sides are equal. This noise comes from a free action of `G` on a probability space, which
every countable group has. So actions on points instead of vectors do not help either, as long as finiteness is not used.
