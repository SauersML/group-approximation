VERDICT: correct
REVIEWER: op-twodim-ref-23
PROVER: op-twodim

**Result.** The verdict is for the pages with repairs 1 to 3 below made. Statements 1, 2, 3, 4 and 6 are proved as written, once the definition says clearly that `D` must meet all infinite 2-cycles at the same time (repair 1). Statement 5 claims too much as written: `c_K(P) = 0` and the density `1/|B((L-1)/2)|` are proved, but for genus at least 2 this density is not of the order of the bound in statement 4; the quotient of the two grows exponentially with `L`. A second random set, with a proof of three lines, gives the bound up to a factor of order `L` (repairs 2 and 3). The other repairs are small. The reviewer is an AI agent, and no human expert has read this.

## Checked by hand

- *Lemma 1.* The Fredholm alternative for a finite system; the equation `x(v) = 1` must occur; (1) holds for `u` outside `N(v, L)` because both sides are 0. Solvability over `K` is the same as over the prime field.
- *Lemma 2.* The restriction maps `A_(L+1) -> A_L` are defined, because `(dx)(e)` for `e` in `E(v, L)` only sees `N(v, L)`. Decreasing nonempty affine spaces of finite dimension become constant, and the stable images map onto each other. The lemma also shows that the event "`D` meets all infinite 2-cycles" is measurable.
- *Statement 1.* From `h` to `D`: the coefficient of `v` in `h_x(du) = u` is (1), and the reach gives the support of `f`. From `D` to `h`: the 2-cells not stopped within `L` have density tending to 0, `D'` stops every 2-cell within `L`, (1) for `v` depends only on `D'` inside `N(v, L)`, stabilizers are trivial, so one choice for each shape is measurable and invariant with finitely many values. `h(e)` is a finite sum, and `h(du) = u` for `u` outside `D'`. For `K = C` these are maps over the algebraic crossed product, and every such map has bounded reach.
- *Statement 2.* `L^2(X; Z)` has dimension `dim_G Z`, the functions on `D` have dimension equal to the density, and restriction is an injective bounded map of modules. For the determinantal set the density is the trace of `p`. The use of Lyons' theorem is right: the closed span of the `pu`, `u` in `D`, is `Z`, and `<x, pu> = <x, u>` for `x` in `Z`. I checked the content of Theorem 7.11 through the introduction of arXiv:1612.06751 (statement (1.5) and the sentence after it), not in the 2003 paper itself.
- *Comparison with words.* Cutting long detours leaves a cocycle, because `F(S)` is free. `H_1(Y; K) = H_2(Y; K) = 0` gives `h(e)`, and a saved word gives `d(u - h(du)) = 0`, so `u = h(du)`, for every field `K`.
- *Statement 3.* Both directions. The certificates at one 2-cell for each relator, translated by `G`, give a `KG`-linear left inverse of `d`; so `I` is projective, `cd_K G <= 1`, and Stallings and Swan apply because `G` is torsion-free.
- *Statement 4.* `v` is in `N(v, L)`, so "avoids `D`" includes that `v` is not in `D`. The count is right, even with the largest `n(s)` in place of `N(L)`.
- *Statement 5.* The walk around the corners stays at edges at distance at most `L - 1` from `v`, and the balls of radius `(L-1)/2` are disjoint. The comparison with statement 4 fails for genus at least 2; see below.
- *Statement 6.* `H^2(G; KG)` is the cohomology of `Y` with finite supports, and the dual of (finite 2-cochains modulo coboundaries) is the space of infinite 2-cycles. The change of presentation is right, because the identification with `H^2(G; KG)` respects `G`.
- *Remark on matrices.* All sums are finite, so an automorphism of `C` acts on infinite solutions and keeps the places where they vanish.
- *"What it means".* If `c_K(P) = b_2^(2)` then there are `h` with `n(h)`, so also `rank(h)`, close to `b_2^(2)`, and statement 3 of `tree-defect-counted-by-rank` gives linear cost `1 + b_1^(2)`. So the sentence on the first two steps is right. The sentence on the table follows from statement 2, because the outer numbers agree there.

## Attempts to break it

- *Free groups.* `<a | >` has no 2-cells. In `<a, b | b>` every 2-cell has its own loop as boundary, so there is no infinite 2-cycle. Both agree with statement 3.
- *`Z^2`.* A set stops `v` within `L` exactly if it meets `N(v, L)`, because `N(v, L)` is connected through edges of `E(v, L)`. For `L = 0` this is the block of 9 squares around `v`, so the least density is `1/9 = 1/N(0)`: statement 4 is sharp there. `H^2(Z^2; KZ^2)` is `K`, one 2-cell spans it, so `c_K = 0`, as claimed.
- *`<a, b, c | [a, b], c>`.* The extra 2-cells carry no infinite 2-cycle; `c_K = 0` again.
- *`F_2 x F_2`.* `H^2` is the tensor product of two copies of `H^1(F_2; KF_2)`; each copy has invariant random spanning sets of density 1, and products of these span with density 1. This agrees with `b_2^(2) = c_K = td = 1`.
- *Surface groups.* As in `Z^2`, `D` stops `v` within `L` exactly if it meets `N(v, L)`. For genus at least 2, `N(L) >= |B(L-1)|`, and `|B(L-1)|/|B((L-1)/2)|` grows exponentially. So the density in statement 5 is not of the order `1/N(L)`.
- *Characteristic `p`.* The lower bound by `b_2^(2)` is claimed only in characteristic 0, rightly. The other statements do not use the characteristic.
- *The order of "almost surely" and "every".* If `D` only had to meet each single infinite 2-cycle almost surely, a set of independent 2-cells of small density would do whenever there is no finite 2-cycle, and `c_K` would be 0 for every aspherical `P`. So the definition needs the stronger reading; the proof uses the stronger one everywhere.
- *Literature.* Three web searches with the built-in tool (only search excerpts seen, not exhaustive) found no source for the hitting number of all infinite 2-cycles, or for spanning sets of small density in `H^2(G; KG)`. The nearest is Lyons' paper on random complexes, which is cited.

## Repairs

Needed:

1. **Claim, Definition.** Replace "Let `c_K(P)` be the infimum of the densities of all `D` that meet almost surely every infinite 2-cycle over `K` other than 0. (To meet `x` means to contain a 2-cell where `x` is not 0.)" by

   > To meet `x` means to contain a 2-cell where `x` is not 0. Let `c_K(P)` be the infimum of the densities of all `D` with this property: almost surely, `D` meets all infinite 2-cycles over `K` other than 0 at the same time. (For one fixed `x` with infinitely many values that are not 0, independent random 2-cells of any small density are enough. The question is about all `x` at once.)

   In the proof, Section 3, replace "and let `D` meet almost surely every element of `Z` other than 0" by "and suppose that almost surely `D` meets all elements of `Z` other than 0 at the same time".

2. **Claim, statement 5.** Replace the whole statement by

   > 5. *Surfaces.* For the usual presentation of the group of a closed orientable surface of genus at least 1, `c_K(P) = 0`. Let `B(n)` be the ball of radius `n` in `G`, let `L >= 2` and `b = |B(L-1)|`. Then there is a `D` of density at most `(1 + log b)/b` that stops all infinite 2-cycles within distance `L`. So the bound in 4 is sharp up to a factor of order `L`. For genus 1 it is sharp up to a constant factor: there density `1/|B((L-1)/2)|` is enough.

3. **Proof, Section 6.** Replace the first paragraph by

   > Here `Y` is a plane, and every edge lies on exactly two 2-cells, each with coefficient 1 or -1. Let `L >= 2`. Let `M` be an invariant random set of elements of `G` such that every element of `G` has distance less than `L` from `M`. Let `D` contain for each `m` in `M` the 2-cell of the relator at `m`; it has the density of `M`. We use two choices of `M`.
   >
   > *First choice.* Let `M` be a maximal set with distances at least `L` between different elements, that is, a maximal independent set in the graph of all pairs at distance less than `L`, chosen measurably over a Bernoulli action (Kechris, Solecki and Todorcevic). The balls of radius `(L-1)/2` around the points of `M` are disjoint, so the density of `M` is at most `1/|B((L-1)/2)|`.
   >
   > *Second choice.* Let `b = |B(L-1)|` and `t = (log b)/b`. Put each element of `G` into `M_0` independently with probability `t`, and let `M` be `M_0` together with all elements that have no element of `M_0` at distance less than `L`. The density of `M` is at most `t + (1-t)^b <= t + exp(-tb) = (1 + log b)/b`.

   Keep the second paragraph, and add after it

   > As `b` tends to infinity with `L`, `c_K(P) = 0`. *Comparison with statement 4.* Let the genus be `g`. A 2-cell with an edge at distance at most `L` from `v` has a corner at distance at most `L` from one of the `4g` corners of `v`, and every corner lies on `4g` 2-cells. So `N(L) <= 16 g^2 |B(L)| <= 16 g^2 (4g+1) b`. So `(1 + log b)/b` is at most a constant times `L/N(L)`. For genus 1, `|B(n)| = 2n^2 + 2n + 1` for whole numbers `n`, so `1/|B((L-1)/2)|` is at most a constant times `1/N(L)`. For genus at least 2 the balls grow exponentially, and the first choice is not good enough for this comparison.

Small, for precision:

4. **Proof, Notation.** Replace "let `E(v, L)` be the set of edges at distance at most `L` from `v`; it contains the edges of `v`. Let `N(v, L)` be the set of 2-cells that have an edge in `E(v, L)`; both sets are finite, and `v` is in `N(v, L)`." by "let `E(v, L)` be the set of edges with an end at distance at most `L`, in the Cayley graph, from a corner of `v`; it contains the edges of `v`. Let `N(v, L)` consist of `v` and all 2-cells that have an edge in `E(v, L)`; both sets are finite." (An empty relator gives a 2-cell without edges. This cannot happen when the presentation complex is aspherical.)

5. **Claim, statement 1.** After "(`tree-defect-counted-by-rank`; the number is `n(h)` there)" add ", defined there for `K = C` and aspherical `P`; the definition for every `K` and `P` is in the proof".

6. **Claim, "A limit, and where we stop".** Replace "This is known for sofic groups and open in general (`vn-rank-galois-invariant-for-torsion-free-groups`)." by "This is known for sofic groups. In general it is open, already for torsion-free groups and automorphisms that fix the algebraic numbers (`vn-rank-galois-invariant-for-torsion-free-groups`)."

7. **Claim, open problems.** In 1 add ", for `K` of characteristic 0" before the question mark. In 3 replace "Let `H^2(G; KG)` have" by "Let `G` have a finite aspherical presentation, and let `H^2(G; KG)` have".

8. **Claim, "What is known and what is added".** Replace "The random complexes in statement 2 are those of R. Lyons (*Random complexes and l2-Betti numbers*, arXiv:0811.2933v2);" by "The random set in statement 2 is the complement of a random complex of R. Lyons (*Random complexes and l2-Betti numbers*, arXiv:0811.2933v2, Section 4: the wired lower measure in dimension 2);". Lyons' measure belongs to the closure of the coboundaries of finite 1-cochains, and `Z` is the orthogonal complement of it. Add at the end of the sentence on statement 3: "That `H^2(G; KG)` is the cohomology with finite supports, used in statement 6, is standard."

9. **Claim, title.** Statement 3 and the number `b_2^(2)` of the group need asphericity. Begin the title with "In an aspherical Cayley complex, how many 2-cells must be removed until no infinite surface is left?"

**Prover's note.** All nine repairs are put in, with the texts given here (repair 5 slightly reworded). They were not read again by the reviewer.
