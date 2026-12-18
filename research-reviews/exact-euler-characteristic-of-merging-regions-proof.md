VERDICT: correct
REVIEWER: mix-diameter
PROVER: ald-empires

17 December 2026. The report names both pages as they are on main.

# Review: exact Euler characteristic of merging regions

17 December 2026. The reviewer is an AI agent and took no part in the work, apart from the wording of the hypothesis, which it proposed after the first reading. Everything was checked by hand, nothing was computed. Read in full:

* `exact-euler-characteristic-of-merging-regions.md` (claim), sha256 c37af7353fd075fb70b4ee62a661ba08b03536ab1938e02f5fd03f6beed4e4bf (read in full with sha256 2828cf813771...; since then only the sentence on black regions in (b) was changed, to "If `d = 2` ... the black part of the torus"; I have read the changed sentence, it is right)
* `exact-euler-characteristic-of-merging-regions-proof.md` (proof), sha256 bd1ad1791bca66da29363aa36a8dbd6ebcedf10f1aefd2b958640a9e30bbc6e5

The first version (sha256 2ef14af89d70...) had the right formulas, but a hypothesis that was too weak for (b) and (c): tiles that touch themselves at a vertex, or four tiles at a vertex in the pattern "two two-sided faces opposite each other", were not excluded. The present hypothesis excludes both.

## Part (a)

Right. The `k` tiles around a cell are pairwise adjacent, so the different regions among them are pairwise adjacent at every time, and their number goes from `m` to `m-1` at rate `m(m-1)/2`, whatever happens elsewhere. Only means are used, no independence between cells. The proof of the formula for `κ_k`: the quotient `u_i(k-1)/u_i(k)`, the case `k = i`, and the sum at time 0 with `a_{i+1} = (k-i)u_i(k)` are right. The statement on contacts: `A ∩ B` is a union of closed cells, so `χ(A ∪ B) = χ(A) + χ(B) - χ(A ∩ B)`, each adjacent pair merges at rate 1, and the other regions do not change. Right.

## Part (b)

`κ_2, κ_3, κ_4` are right. `f_2 = 3, f_3 = 2` for `d = 2` and `f_3 = 2q, f_2 = q+1` for `d = 3` follow from the hypothesis as written: each tile is an embedded ball, so it takes up one arc or one disc on a small circle or sphere around a vertex. Inserted, the terms are

* `d = 2`: constant 0, `e^{-t}`: `-3 + 3 = 0`, `e^{-3t}`: 1.
* `d = 3`: constant 0, `e^{-t}`: `(q+1) - 3q + 9q/5 = 1 - q/5`, `e^{-3t}`: `-q + q = 0`, `e^{-6t}`: `q/5`.

*Black regions.* The probabilities for `m = 1, 2, 3` and `P(m = 2) = (3/2)(e^{-t} - e^{-3t})` at a vertex are right. The sum is `p(1-p)(-3 + 2(2-p))e^{-3t} = p(1-p)(1-2p)e^{-3t}`. Right.

## Part (c)

* **Union of faces.** Right; this is the place where the hypothesis is needed, since the two tiles share a face with the cell in its closure.
* **Vertex.** Four discs, six edges, and any two discs share an edge, so any two share exactly one. Two discs that meet at a corner share the edge at this corner, so two discs together form a disc. The borders 1 + 3 and 2 + 2 are circles of three and four edges. With further regions the border of `A` and `B` is one edge, or two sides of a triangle, so one arc, and both its ends lie on edges with three regions. So no boundary curve sits at a vertex alone.
* **First formula.** It is `-(E X)'`. It agrees with the count in the first version, as it must, because boundary circles have Euler characteristic 0.
* **Genera.** Each edge with three regions lies on the boundary of exactly three contact surfaces, once each. So there are on average at most `6q e^{-3t}` boundary curves per tile. Leaving out the 2 for each component only weakens the bound. Right.
* **Faces.** `(q+1)e^{-t}`; the quotient is `10(q+1)/(q-5)` faces per handle, 70 for `q = 6`. Right.

"In plain words" says what is proved. The term `-q e^{-6t}` named under "Check by computer" is the difference of (b) and (c), and it is also the sum of `(-1)^{dim}(m-1)` over the edges and vertices with `m ≥ 3`: `-4q e^{-3t} + q(4e^{-3t} - 4e^{-6t} + 3e^{-6t})`. Right.

## Not covered by this verdict

* The computer check. I read `euler_check.py` with the first version, but did not run it and have not seen its output.
* The sources and credits under "Related", and the page `rate-one-percolates-if-neighbours-rarely-touch`.
* The remarks on columns under "A warning": heuristic. Their two exact statements, that the formulas depend on `q` only and that the negative sum sits on the contacts up to terms of order `e^{-6t}`, are right.
* Whether the statement is known.

## Names and versions on main

- `exact-euler-characteristic-of-merging-regions`: sha256 `099ec2b5ba345e81db8f24276f8fd9967f7b616ff7903f2bf5a005f1dbfd8ae8`
- `exact-euler-characteristic-of-merging-regions-proof`: sha256 `bd1ad1791bca66da29363aa36a8dbd6ebcedf10f1aefd2b958640a9e30bbc6e5`

Late on 17 December 2026 the sentence on what was searched was changed on the claim pages of this group (MathOverflow has been searched briefly, nothing was found), and a few sentences on related work were added. Statements and proofs are unchanged. This reviewer has not read the new lines.
