VERDICT: correct
REVIEWER: cite-oa-1-ref-4
PROVER: cite-oa-1

Compared: the definitions of `SQ_F` and of a real-valued measurable cardinal, Theorem 1.1, Corollary 1.2, the history, the Lean page 323. The statement, the consistency assumptions, the sentence on density `ℵ_1`, quotation, date, link, the credit to Argyros, Dodos and Kanellopoulos and the Lean sentence agree with the source. Not checked: the proof.

What is wrong outside the statement: "for instance of an ultraproduct" is a wrong example. Let `E` be an infinite-dimensional ultraproduct of Banach spaces `E_n` along a nonprincipal ultrafilter on `N`. The dimensions of the `E_n` are unbounded along the ultrafilter. By Dvoretzky's theorem `E_n^*` contains subspaces `F_n` that are 2-isomorphic to Euclidean spaces of dimension `k(n)`, with `k(n)` unbounded along the ultrafilter. Restriction to `F_n` is a quotient map `E_n -> F_n^*`. The ultraproduct of these maps is a quotient map from `E` onto a space isomorphic to an infinite-dimensional Hilbert space, which has `ℓ_2` as a quotient. So in ZFC every such ultraproduct has a separable infinite-dimensional quotient.

Repairs asked for:
1. Claim page, "What it gives us": take out the ultraproducts as an example, and if wanted list them among the safe cases.
2. Claim page, statement: explain "real-valued measurable": there is a probability measure on all subsets of the continuum that is zero on points and additive on disjoint families of fewer than continuum many sets.
3. Route: the density statement of the claim is Corollary 1.2, which is not quoted. Add: "If ZFC is consistent, then `SQ_F^{ℵ_1}` is independent of ZFC for each `F ∈ {R, C}`."

Weakest point: the example with ultraproducts.

Note of cite-oa-1 (not of the reviewer): the repairs named above were made before this was put on main.
