VERDICT: correct
REVIEWER: crowd-ref-2
PROVER: op-fluids

Review of *op-crowds-on-lines-planes-trees-and-products* (claim and proof), called page B. It uses Theorems 1 and 2 of *op-crowd-moves-are-neighbour-swaps-up-to-flow*, called page A. This review takes those two theorems as given.

sha256 of the files as reviewed (third version):

- claim: `8ed8a68c0a7da092900a61fbfb7327b82384b694d460ebd5d42663b958fcb472`
- proof: `0f6027b2de395ef65d9918fa70eecfa04babdc1e1fd799914b529a2aa996ae59`

Read before: first version, claim `e502ae94904c091a0ce80a3ef51d3aa3fdc14a553ca223c489ef726937f96075`, proof `536ba6463460d3a5b41df58649f04d4de4989efe9cba3e51573449e9f354be43`; second version, claim `6e77e7ed26961cd4287ea3b5b33be98ebe626adeed228334c173912cc378e207`, proof `82fea60e30ccaad0d3bf850329701b6e5a4ca4779a9732e597580c3aa2ed7848`.

The theorems, the proofs and the examples are right and complete as they stand. All corrections to the first and the second version have been made.

## What was checked

**Theorem 1 (trees).** A closed walk in a tree crosses each edge equally often in both directions, because removing the edge disconnects the tree. So every sum of small whirls is 0 and `H(X)` is the group of all flows. A shortest path in a tree is unique and crosses an edge exactly when its ends lie on different sides. So the criterion on people is the flow criterion. On the line, conservation at each vertex makes the flow constant, and each integer constant is a flow. So `H = Z`. The statement is also right for finite trees (there every flow is 0) and for trees with leaves.

**Theorem 2 (plane), existence and sign of the height.** Take the edge from `v` to the east. Its left side is the north side. Going round `v` against the clock, this edge is crossed from its right side to its left side, so `h` changes by `h(left) − h(right) = φ(edge out of v)`. The sum over the four edges is the total flow out of `v`, which is 0. Closed walks in the dual grid are sums of the unit walks round the vertices, so `h` exists and is unique up to a constant. The difference across an edge is `|φ(e)|`, which is bounded.

**Theorem 2, bounded heights.** The walk round a square `f` with `f` on its left contributes `+1` to `h(left) − h(right)` on each of its edges. So `Σ h(f)·(walk round f)` has the flow `h(left) − h(right) = φ`. Each vertex lies on four squares, so the family is bounded if `h` is. Conversely, the winding number of a closed walk rises by 1 when an edge is crossed from right to left, so it is a height for the walk. It is at most the length in absolute value (count the crossings of a ray), and it is 0 outside the bounding box. At most (number of places within a fixed distance) × `N` walks matter for a given square, so the sum is locally finite and bounded. Two heights of one flow differ by a constant. A program confirmed the winding number formula with its sign on 300 random closed walks.

**Theorem 2, the group.** `h ↦ φ` maps the functions with bounded differences onto the flows, with kernel the constants. The preimage of the flows that consist of small whirls is the set of bounded functions, which contains the constants. So the isomorphism is right.

**Theorem 3, drift.** The sums of `f∘h` and `f` over the cube differ only on `h(cube) Δ cube`, which lies within `|h|` of the boundary and has at most `c·n^{d−1}` points. So the averages agree in the limit. `gh(x) − x = (g(hx) − hx) + (hx − x)` then gives additivity. For a round the terms of `x` and `σ(x)` cancel when both are in the cube. The limit must be taken along a *non-principal* ultrafilter, as the second version says. For a principal one `D` is the average over one cube, which is not a homomorphism.

**Theorem 3, one line.** `nv + kw = n'v + k'w` forces `k = k'` and `n = n'`, because `w` is not a real multiple of `v`. On row 0, `P` moves forward and `P'` does nothing. On odd rows `P` goes back and `P'` forward. On even rows from 2 on `P` goes forward and `P'` back. So `P'P` is the shift of row 0. The two swaps for `P` send `(n, 2k) → (n, 2k+1) → (n+1, 2k)` and `(n, 2k+1) → (n, 2k) → (n−1, 2k+1)`, as claimed. The displacements are at most `|v| + |w|`. The vector `v` need not be primitive. A program confirmed the four steps.

**Theorem 4, debts to infinity.** The quoted fact is right: Theorem 32, (i) ⇔ (ii) ⇔ (vi), of Ceccherini-Silberstein, Grigorchuk and de la Harpe says that a locally finite metric space is paradoxical if and only if there is a map with bounded displacement and exactly two preimages everywhere, and if and only if the Følner condition fails. Choosing one preimage as `a(x)` and the other as `b(x)` gives injective maps with disjoint images. The points `a^n b(x)` are pairwise different: from `a^n b(x) = a^m b(y)` with `n ≤ m` one gets `b(x) = a^{m−n}b(y)`, so `m = n` and `x = y`. So each vertex is the start of at most two connecting paths, and these have bounded length. The bound `N` for all walks together follows.

**Theorem 4, the maps `k_1` and `k_2`.** With `∂ =` in minus out, `r_x` has boundary `−x`: one unit leaves `x`, and every other vertex is visited finitely often with equal in and out. So `k(f) = −Σ f(x) r_x` satisfies `∂k = id`. At each edge at most `N` walks count, so `k` maps bounded functions to bounded functions. All double sums at one place are finite, so operators in different coordinates commute. The function `k_1φ_2` changes its sign with the direction of `e` and of `e'`, as is needed for a function on squares.

**Theorem 4, the square.** For `e = (a→b)` and `e' = (c→d)` the walk is `(a,c) → (b,c) → (b,d) → (a,d)`. Its first part is `e×c − e×d = −e×∂e'`, its second part `b×e' − a×e' = ∂e×e'`. So the sum over squares is `(−∂_2 s, ∂_1 s)`. A program confirmed this with its signs on 40 products of random graphs. First step: `∂_1k_1φ_2 = φ_2`, so `(φ_1 + ∂_2k_1φ_2, 0)` is left, and `∂_1ω = 0` because it is a flow. Second step: `−∂_2(−k_2ω) = ω` and `∂_1(−k_2ω) = −k_2∂_1ω = 0`. So every flow is a sum of walks of length 4, boundedly many at each vertex.

**Theorem 4, conclusion.** `X × Y` is infinite, connected and of bounded degree, so Theorem 2 of page A applies. A tree in which all degrees are at least 3 is not amenable: a finite set `F` has at least `3|F| − 2(|F| − 1) = |F| + 2` boundary edges.

**Examples.** The heights of the four row examples were computed by hand and by program: a step, a staircase, `0, 1, 0, 1, …`, and a valley with slope 1 on both sides. The drift of the last one is 0, because in the cube `n + 1` rows go right and `n` rows go left. For `F_2 × F_2` with neighbours `x` and `xs`, the map `x ↦ xu` has displacement `|u|` everywhere.

**New: graphs that are quasi-isometric to the line.** Let `f` be a quasi-isometry from the graph to `Z`, and let `A = {f ≥ 0}`. An edge between `A` and its complement joins two points at which `|f|` is bounded, and `f` has finite fibres, because the degrees are bounded. So the cut is finite, and a set `A` as in the proof exists. The net flow out of `A` is 0 for a closed walk. At most `N` walks of a bounded family pass each of the finitely many vertices at the cut, so the sum is finite and the map is defined on `H(X)`. A simple path from one end to the other ends in `A` and begins outside, or the other way round, so its value is 1 or −1. Uniformly finite homology is invariant under quasi-isometry, so `H(X) ≅ Z`, and a surjective homomorphism from `Z` to `Z` is an isomorphism. The path of a person from `x` to `g(x)` leaves `A` once more than it enters it exactly if `x ∈ A` and `g(x) ∉ A`. So the count of people is right, and it does not depend on the paths.

**New: other tessellations.** For tiles with finitely many sides the three facts hold.
(1) The sum of the prescribed changes round a vertex is the flow out of it, and the plane is simply connected, so the height exists.
(2) Clear, with `p` sides and `q` tiles at each vertex.
(3) A tile outside the disc can be joined to infinity outside the disc, so its winding number is 0. An edge lies on two tiles only, so a way that meets no tile twice crosses each edge at most once. The change of the winding number over an edge is at most the number of times the walk uses this edge, and the sum of these numbers is at most `N`.
A walk whose disc meets a given tile starts within a bounded distance of this tile, so only a bounded number of walks count. The distance of tiles gives a flow with values at most 1 and an unbounded height, so `H(X) ≠ 0`. If the tiles have infinitely many sides, fact (2) fails, and so does the theorem. For three such tiles at each vertex `X` is the tree in which every vertex has three neighbours. A step along one line of this tree has the bounded height 0 and 1, but by Theorem 1 it is not a product of finitely many rounds. The third version therefore asks for polygons with finitely many sides, finitely many at each vertex.

**New: the table.** Ladder: the exchange of the two sides is one round. One side to the right and the other to the left is a product of two involutions, and the number at the cut is `1 − 1 = 0`. All to the right gives 2. Tree: a step along one line gives the flow 1 on its edges. Hyperbolic plane: a step along one line has the height 0 on one side and 1 on the other. The remark on growth is right: both networks grow exponentially, and only for the product `H = 0`.

**New: the picture with the heights.** The four maps agree with the values computed by program, and with the rule for the sign.

**New: the quotation of Bottinelli and Kaiser.** Theorem 6.10 is the right place. Their three conditions for a transitive graph with `H_1^{uf} ≠ 0` are: more than one end; large circuits, which means `C_r ≠ C_∞` for every `r`; no pure `H_1^{uf}`-expansion. Here `C_r` is the group of sums of circuits of length at most `r` with bounded coefficients, and `C_∞` is the union of all `C_r`. The third version states the second condition in this precise form: some `C_R` is equal to `C_∞`. We compared the statement and did not check their proof. That these are exactly the transitive networks on which every bounded move is a product of finitely many rounds follows from Theorem 1 of page A, because the map onto `H(X)` is surjective.

## Weakest point

The characterisation of the transitive networks rests on Theorem 6.10 of the paper of Bottinelli and Kaiser, whose proof we did not check. The page quotes it as the result of its authors, and no theorem on the page depends on it.

## Required corrections

None.

Corrections made since the first version: a non-principal ultrafilter in Theorem 3; the credit to Diana and Nowak and to Bottinelli and Kaiser; "of bounded degree" for graphs that are quasi-isometric to the line; polygons with finitely many sides in Theorem 2; the exact second condition of Bottinelli and Kaiser.

## Optional remarks

1. On trees one can do without page A; the review of page A has a short proof with an explicit number of rounds.
2. The text for readers from school that goes with the page was read too. It now says who is a neighbour, and that the height must stay between two fixed numbers. We have no further remarks on it.

## Sources and earlier work

Read in the papers themselves: Ceccherini-Silberstein, Grigorchuk and de la Harpe (Section III.1, Theorem 32); Diana and Nowak (introduction, Theorems 1, 2 and 14 and their proofs); Bottinelli and Kaiser (Sections 1 to 3 and 6, with Proposition 2.4, Theorem 3.6 and Theorem 6.10).

Diana and Nowak, Theorem 14: for non-amenable, locally finite simplicial complexes `X` and `Y` and `R = Z` or `R` the group `H_1^{(∞)}(X × Y; R)` is 0. Their sketch of the proof first moves the vertical edges away along tails in `X` and then bounds the rest along tails in `Y`. This is the first and second step on page B.

We found no earlier statement of the consequences for permutations (which bounded moves of the plane or of a product of two trees are products of finitely many rounds). For `Z^d`, however, the general criterion can be deduced from a theorem of H. Matui; see the review of page A.

Queries used for this page: "Ceccherini-Silberstein Grigorchuk de la Harpe Amenability and paradoxical decompositions for pseudogroups and for discrete metric spaces arXiv"; "uniformly finite homology products of trees Diana Blank uniformly finite homology vanishing non-amenable product"; "Block Weinberger Large scale homology theories and geometry uniformly finite homology degree one amenable product Künneth".
