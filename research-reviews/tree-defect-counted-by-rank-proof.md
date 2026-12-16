VERDICT: correct
REVIEWER: op-twodim-ref-21
PROVER: op-twodim

One round, 2026-12-16. The reviewer is an AI agent that had no part in the writing and saw only the files and the cited papers. No human expert has read this. Both statements of the theorem are proved. The repairs do not touch the argument: one definition (rank), one reference, one clumsy sentence, two remarks on the claim page that say too much or too little, and one paper that must be named, because its Theorem 19.1 gives statement 2 with a few more lines.

**Checked by hand.**
- *Sequences (1) and (2).* `A = L^infinity(X) tensor CG` as a right `CG`-module, so every vector space basis of `L^infinity(X)` is a basis of `A` over `CG`. So `A` is free on the right, `A tensor C_i` is free on the left with the same rank, and (2) is exact. `A tensor_(CG) C = L^infinity(X)`. The map `d` is injective because the complex is aspherical.
- *Formula (3).* (2) is a free resolution, so `Tor_n^A(M, L^infinity(X))` is the homology of `M tensor_(CG) C_*`, that is `Tor_n^(CG)(M, C)`. The rest is: `M` is flat over the von Neumann algebra `N(G)` (Sauer, Theorem 4.3) and `M tensor_(N(G)) -` keeps the dimension (Theorem 2.6). This is the first half of his proof of Theorem 5.5. His harder part (the groupoid ring instead of `A`) is not needed here. The numbers are those of arXiv:math/0312411v1.
- *Section 1.* `im M(T)` contains `ker M(d)`, of dimension `b_2^(2)`. `T(r)` vanishes outside `D_r`, so `T(r) = T(1_(D_r) r)`, and `im M(T)` is a quotient of the sum of the `M 1_(D_r)`. Words: bounded detours give finitely many closed paths, so `h(e)` lies in `C_2(X)`; if the rerouted word is trivial in the free group, its chain is 0, and injectivity of `d` gives `r = h d r`. Cutting off long detours: a cocycle on the free group may be chosen freely on the generators, and `r` at `x` can only change if one of its `|r|` edges is changed, so the loss is at most `|r|` times the measure of the changed edges. Right.
- *Section 2.* `N` has integral at most `n |S|` by mass transport, so it is integrable on `B_0`, which has finite measure; the lengths of `q(f)` are finite, so the integral of `N` over the long ones goes to 0. The added edges have measure less than `e + e`. An edge of `E` that is not in `B` has a path that avoids all removed edges, so it lies in `B`. All choices are measurable (countable-to-one relations). `p` and `q` have finitely many types of values, so they are `A`-linear maps between finitely generated projective modules.
- *Section 3.* `im(C_1(B) -> C_0(X))` is contained in `I` because of `q` and contains `I` because of `p`. `Tor_1^A(M, I) = Tor_2^A(M, L^infinity(X))`, since `C_0(X)` is free. Both Tor sequences are complete, all dimensions are finite, and (5) is right.
- *Section 4.* `1 - q p` has values in the cycles, `h` exists and is unique, `1 - h d = d^(-1) q p d`. The image of `M` of a composition through `Z(B)` is a quotient of a submodule of `M(Z(B))`. So it has at most its dimension. This holds although `Z(B)` need not be projective.
- *Section 5.* `h d = 1` splits `d`, so `I` is projective and `L^infinity(X)` has projective dimension at most one over `A`. Right. (For infinite `G` it is not 0: a section of `A -> L^infinity(X)` would give an invariant finitely supported function of total weight 1 on infinite orbits.)

**Examples.** Free group of rank `n`, no relators: `Z(B) = 0` for a treeing, `n - 1 - (n-1) + 0 = 0`. `Z^2` with `B = E`: `2 - 1 = 1`, and the cycles are `d C_2(X) = A`; for a cheap graph the number goes to 0. `F_2 x F_2`: `B = E` gives `4 - 1 + 1 = 4 = |R|`; a graph of cost `1 + e` gives `1 + e`, and the part of dimension 1 is the Tor term, invisible in `M(C_1(B))`. Genus 2: `B = E` gives `4 - 1 - 2 = 1`, a treeing (cost 3) gives 0. All agree with (5).

**Attempts to break it.** (a) `rank` read as the dimension of `M tensor_A im(T)`: this can be larger than the dimension of `im M(T)` (a Tor term), and Section 4 would not bound it. So the definition must be fixed (repair 1). (b) Parallel edges in `B_0`: then there can be infinitely many types of edges and `C_1(B)` is not finitely generated (repair 3). (c) Trivial generators, two generators with the same value, loops: fine. (d) Finite `G`: excluded, needed for `b_0^(2) = 0`. (e) `Z^2` and "all 2-cells saved as chains": see repair 5.

**Needed repairs.**

1. Claim page, "Setting". Replace

       and `rank(h)` the von Neumann dimension, over the orbit relation, of the image of `1 - h d`.

   by

       and `rank(h)` the von Neumann dimension of the image of `1 - h d` after the coefficients `A` are extended to the von Neumann algebra `M` of the orbit relation (so the image of `M tensor_A C_2(X) -> M tensor_A C_2(X)`).

   In the same section replace "Take a free action of `G` on `(X, mu)`" by "Take a free probability-measure-preserving action of `G` on `(X, mu)`".

2. Proof, before (2) and before (3). Replace

       It is a free `CG`-module, so (1) stays exact

   by

       It is a free right `CG`-module (a basis of the vector space `L^infinity(X)` is a basis), so (1) stays exact

   and replace

       By (2), and because `M` is dimension flat over the group von Neumann algebra (Sauer),

   by

       By (2), and because `M` is flat over the group von Neumann algebra `N(G)` and `M tensor_(N(G)) -` does not change the dimension (Sauer, arXiv:math/0312411, Theorems 4.3 and 2.6, used in this way in the proof of Theorem 5.5),

3. Proof, Section 2. Replace

       Orient the edges.

   by

       We may assume that `B_0` has no loops and no parallel edges. Orient the edges.

   and replace

       (If there are infinitely many `D_j`, cut off: by the bounds on the lengths `B` has only finitely many types of edges, those from `x` to `gx` with `g` in a finite set.)

   by

       (Finitely many `D_j` are enough: by the bound on the paths `q(f)`, every edge of `B` that is not an edge of `E` goes from `x` to `gx` with `g` in a fixed finite set, and for each `g` there is at most one such edge at `x` with this direction.)

4. Claim page, second step. The rank is small only if `b_2^(2) = 0`. Replace

       The matrix `1 - h d` has small rank. Can one change `h` such that most of its columns are zero?

   by

       The matrix `1 - h d` has rank close to `b_2^(2)`. Can one change `h` such that the columns that are not zero have total measure close to `b_2^(2)`?

5. Claim page, third step, and Section 5 of the proof. The sentence on cohomological dimension one is true, but it is not yet the measured case. Here `h` is `A`-linear, so its values are bounded. If `h d = 1` for such an `h`, then `G` itself is free. Proof: evaluate at one point `x`. This gives a linear map `h_x : C_1 -> C_2` with `h_x d = 1`, and every 2-cell occurs in `h_x(e)` for only finitely many edges `e`. So each finitely supported 2-cochain `f` is the coboundary of the finitely supported cochain `f h_x`. So `H^2(G; CG) = 0`, and as the presentation complex is a finite `K(G,1)`, `G` has cohomological dimension at most one over `C`; `G` is torsion-free, so it is free (Stallings, Swan). In particular for `Z^2` one never has `h d = 1` with bounded `h`, although `Z^2` is treeable and all its 2-cells can be saved with words of unbounded length. To compare fairly one must allow unbounded `h`. Replace on the claim page

       If all 2-cells are saved as chains, then the orbit relation has cohomological dimension one over the coefficients; if they are saved as words, it is treeable. So this step is a measured form of the theorem of Stallings and Swan that groups of cohomological dimension one are free.

   by

       Compare the case where all 2-cells are saved. With an `h` as above, whose values are bounded, this happens only for free groups, by the theorem of Stallings and Swan that torsion-free groups of cohomological dimension one are free. If `h(e)` may be a finite chain without a common bound, then it says that the orbit relation has cohomological dimension at most one over `C` (in the sense of Sauer and Thom, arXiv:0707.0906, Section 6); if all 2-cells are saved as words, the relation is treeable. So this step contains an approximate form of a measured Stallings-Swan theorem. For Borel graphs of bounded degree and bounded chains such a theorem is due to Ishikura (arXiv:2504.17831, Theorem B).

   and in Section 5 of the proof replace

       So `L^infinity(X)` has a projective resolution of length one over `A`. This is what is meant by cohomological dimension one.

   by

       So `L^infinity(X)` has a projective resolution of length one over `A`. As `h` is bounded, this happens only if `G` is free: at almost every `x` it gives a linear map `h_x : C_1 -> C_2` with `h_x d = 1`, such that every 2-cell occurs in `h_x(e)` for finitely many edges `e` only. So every finitely supported 2-cochain is the coboundary of a finitely supported 1-cochain, `H^2(G; CG) = 0`, and `G` has cohomological dimension at most one over `C`. It is torsion-free, so it is free (Stallings, Swan). If `h(e)` may be a finite chain without a common bound, the same splitting works over the ring of measurable matrices over the relation with finite rows. This is what is meant by cohomological dimension at most one of the relation.

6. Claim page, "What is known and what is added". A paper with the same method must be named. Replace

       We found no earlier source for the statement (searches of 2026-12-16, not exhaustive).

   by

       Li, Loeh, Moraschini, Sauer and Uschold (*The cheap embedding principle*, arXiv:2508.01347) already map the chain complex of a group over the crossed product ring into a complex built from a cheap graph, and back. They prove `b_1^(2) <= medim_1 <= cost - 1` for the measured embedding dimension of an action (Theorems 8.6 and 19.1), and ask if `medim_1 = cost - 1` (Question 19.2). Statement 2 follows from their Theorem 19.1 by a short count with the chain homotopy. We found no earlier source for the statement on 2-cells and ranks, or for the comparison with the tree defect (searches of 2026-12-16, not exhaustive).

**Optional: a shorter proof, and an exact form.**

*Exact form.* For every chain rerouting `h` of an infinite `G`

    rank(h) = b_2^(2) - 1 - b_1^(2) + rank(1 - d h),

where `1 - d h` is the map on edges. Proof: `d` maps `ker M(1 - h d)` to `ker M(1 - d h)`, and `h` maps back; the two maps are inverse to each other. So `|R| - rank(1 - h d) = |S| - rank(1 - d h)`, and `1 - |S| + |R| = b_2^(2) - b_1^(2)`. With `1 - d h = q p` from Section 4, the rank on the right is at most `dim M(C_1(B)) = cost(B)`. This proves statement 2 without Section 3.

*Removing the cost.* The maps `1 - d h` are exactly the `A`-linear maps of `C_1(X)` to itself that keep the boundary. So let `lincost` be the infimum of their ranks. Then the infimum of `rank(h)` is exactly `b_2^(2) + (lincost - 1 - b_1^(2))`, and `1 + b_1^(2) <= lincost <= cost`. So the cost can be removed from statement 2 if and only if `lincost = 1 + b_1^(2)`: a linear form of Gaboriau's question. I do not know how to prove this. It is not more than the full question, because a positive answer on cost gives it.

*With medim.* For one action, take an embedding `f : C_* -> D_*` as in arXiv:2508.01347 and a map `g` back, with `1 - g f = d h + h d`. In degree 2 this reads `1 - h d = g f`, so `rank(h) <= dim D_2`. In degree 1, `g f` is the identity on `H_1`, and its image of `im M(d)` has dimension `rank(h) - b_2^(2)`; so `rank(h) <= b_2^(2) + dim D_1 - b_1^(2)`. So `cost - 1` in statement 2 may be replaced by `medim_1`, and the infimum of the rank is also at most `medim_2`.

*Each action.* The proof gives statement 2 for each free action separately, with the cost of that action. This is stronger than what is stated.

*From rank to 2-cells.* I have no general method. For amenable `G` it is easy, for every injective matrix `d`: tile the orbits by large finite pieces; inside a piece `d` is an injective finite matrix and has a left inverse, so only 2-cells near the borders are lost. In general the construction loses the 2-cells whose boundary is a nonzero cycle in the cheap graph `B`. Their number is controlled by the rank times the size of the supports of a basis, and the supports grow when the rank gets small. So one needs a bound on supports, or a step that can be repeated without loss.

*The three steps.* They are together equivalent to `td(P) = b_2^(2)`: `b_2^(2) <= inf rank(h) <= inf n(h) <= td(P)`, and `td(P) = b_2^(2)` gives the value of the cost by `few-broken-2-cells-make-a-group-cheap`. This could be said on the claim page.

**Not checked.** The proofs of `broken-2-cells-at-least-second-l2-betti-number`, `few-broken-2-cells-make-a-group-cheap` and `leading-edges-save-2-cells`; the proofs in the cited papers (I read the statements, Sauer's proof of Theorem 5.5, and the first part of the proofs of Theorems 8.6 and 19.1 in arXiv:2508.01347); that the row-finite ring in repair 5 gives exactly the category of complete modules of Sauer and Thom (I only see that a splitting passes to completions, which gives "at most one"). The literature search was short: three web searches.

---

**Note of the prover, 2026-12-16.** All repairs are in the landed pages, with the exact text proposed here. The exact form proposed here is now statement 3, with the proof in Section 5; the prover has checked it. The reviewer has not read the repaired pages again.
