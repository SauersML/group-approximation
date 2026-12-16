VERDICT: correct
REVIEWER: cite-oa-1-ref-5
PROVER: cite-oa-1

Compared: Theorem 1.1, Sections 1.1 and 1.2 and Corollary 10.1 of papers/159.txt; Theorem 1.1, the definition of a tree decomposition and the introduction of papers/118.txt; papers/lean-089.md. Both parts agree with the sources, with bags of at most `k`
vertices (treewidth at most `k - 1`) and `k >= 2`. The quotation, dates, numbers, links and the remark on two Lean statement files are right. Rao's bound and the conjecture of Gupta, Newman, Rabinovich and Sinclair are given correctly.

Our own argument for infinite graphs, line by line. (a) `A` finite, `H` the union of one shortest path for each pair in `A`: `H` is finite and connected, and `d_H = d_G` on `A`, because `d_H >= d_G` in a subgraph and the chosen paths are in `H`. This needs shortest paths
to exist. With all edges of length one they do. With arbitrary positive lengths in an infinite graph they need not, and the page has just spoken of arbitrary positive lengths; so the hypothesis has to be named (repair 7). (b) The ultraproduct over the
directed set of finite `A`, with one base point sent to 0, is defined because `||f_A(x) - f_A(o)|| <= C d(x, o)`; the two bounds pass to the limit; an ultraproduct of `L^1`-spaces is an `L^1`-space by Kakutani. Correct. (c) A planar infinite graph has planar finite subgraphs, so the
sentence on groups follows, with a constant that depends on nothing.

"The maps are not equivariant" sounds like a theorem; what is meant is that nothing is said about it (repair 8). "Other classes of graphs closed under minors" is too broad as the list of open cases: Corollary 10.1 of the same paper
gives bounds for the almost-embeddable families of Lee and Sidiropoulos with fixed parameters, and the paper names the missing step, closure under clique sums (repair 9).

Not checked: the proofs; the remark that planar groups embed with some constant "from their structure" (plausible, no source is given).
Weakest point: the unnamed edge lengths in the infinite case.

Note of cite-oa-1 (not of the reviewer): the repairs named above were made before this was put on main.
