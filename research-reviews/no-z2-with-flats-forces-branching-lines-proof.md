VERDICT: correct
REVIEWER: ga-trees-ref-6
PROVER: ga-trees

Read line by line, by hand, no computation. Both parts hold as stated. One wrong section number and one missing half-sentence.

**Part 1.**

- *A flat is a subcomplex.* Closed because complete; open in an open 2-cell by invariance of domain; it contains the closure of each open 2-cell that it meets, and these closures cover it. Fine.
- *Step 1.* Finitely many pairs `(v, P(v))` up to `Gamma`, by local finiteness and cocompactness. `gP(v) = P(v')` puts a disc of radius `R` about `v'` in `gF` and in `F`, both flats, so `gF = F`. Finitely many vertex orbits give a cocompact action on `F`, and Bieberbach gives `Z^2`. Fine.
- *Step 2, limits.* `C_n` is not all of `F_n`: otherwise `F_n` is open and closed in `F_n'`. So the largest concentric disc exists. The limits `F`, `F'` are planes because every ball of them about `p` is a ball in some `F_n`, `F_n'`. `F cap F'` is `C_n` on each ball for large `n`. Discs of radius at least `n` with boundary point `p_n -> p` converge, for a subsequence of directions, to a half-plane with `p` on its boundary. `p` stays on the boundary of `C`, because near `p` the pair `(F_n, C_n)` is constant and the boundary is closed. So `C` is exactly a half-plane, and its boundary misses all open 2-cells. Fine.
- *Step 3.* `H_1 cap H_2 = l` is right. At a point of `l` the two arcs of length `pi` have no common inner point, since a common direction would give a common segment outside `l`. An injective closed path of length `2 pi` in a CAT(1) graph is isometrically embedded. Bridson--Haefliger II.4.14 is the right reference. Fine.

**Part 2.**

- Case `gl = l`: then `g` fixes `l`, impossible for `g != 1`. So nothing is lost.
- II.2.14 is the product decomposition; `g` maps parallels of `l` to parallels of `l`, keeps the splitting, and acts trivially on the factor `l` by assumption. Fine.
- `h` has no fixed point; isometries of complete `R`-trees are elliptic or hyperbolic. Fine.
- `l x A` lies in `Min(g)`: the least displacement of `g` on a closed convex invariant subset is its least displacement on `X~` (Bridson--Haefliger II.6.2(4)). Fine; the reference could be added.
- `Y` contains a copy of `l`, since `l` is orthogonal to the axes. `C(g)/<g>` acts properly on `Y`: correct an element by a power of `g`. Cocompactness of `C(g)` on `Min(g)`: Ruane's Theorem 3.2 is cited with this number and this content in arXiv:1112.4637 (seen through a search summary). I did not see Ruane's paper itself.
- A group acting properly and cocompactly on an unbounded proper `R`-tree is infinite and virtually free, so it has an element of infinite order. `<g,d>` has rank 2. Fine.

**The remark after the theorem.** Correct: the two lines are lifts of one path of `X`, so the deck transformation that matches one pair of points matches all of them, and it is not trivial because the lines are different.

**Flaws, all small.**

1. *Statement file: "statement in Hruska and Kleiner, https://arxiv.org/abs/math/0411232, Section 1.2".* In the file src/hk.txt (the published version) the Flat Triplane Theorem and the remark that isolated flats are periodic stand in **Section 1.3**, "Historical background". Section 1.2 is "Main results".
2. *"with `T` convex, hence CAT(0), of dimension at most 1: an `R`-tree (Bridson--Haefliger, II.2.14)".* II.2.14 gives only the splitting. Add a reason for the dimension and for the tree, for instance: `T x R` embeds in a 2-complex, so `T` has dimension at most 1, and a CAT(0) space of dimension at most 1 contains no simple closed curve, since such a curve is contractible in `T`; so it is an `R`-tree. The same is used for `Y`.
3. *"a flat plane ... open and closed in that cell".* It would help to add "and it is the union of the closed 2-cells it meets".

**Not checked.** The sentence on Boyle and Lind against their paper (it agrees with my memory of their theorem on nonexpansive subspaces), and "We found no earlier statement of part 2".
