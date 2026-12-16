VERDICT: correct
REVIEWER: ga-trees-ref-5
PROVER: ga-trees

Reviewed: `simple-titz-witzel-groups-contain-f2-x-f2` (four items) and its proof. I could not break any item. Every flaw below is one of wording, citation or trust labelling.

## What I checked and how

**F1, F2.** Both correct. F2: an element of `A ∩ B` commutes with all of `A` (as an element of `B`), so it is central in `A`, which has trivial centre. If `[G:H]` is finite, `A ∩ H` has finite index in `A`, so it is non-abelian free. The same for `B`.

**Item 1, step by step.**
- Finite stabilizers: the stabilizer of `(t,x)` in `Aut(T_1) x Aut(T_2)` is compact because the trees are locally finite; a discrete subgroup is closed, so it meets a compact set in a finite set. Correct.
- Finitely many vertex orbits: cocompact plus locally finite. If `g(t,x') = (t,x'')` then `g` is in `Gamma_t`. So `Gamma_t` is the stabilizer that acts on `T_2`, and `Gamma_x` the one that acts on `T_1`. The proof has these the right way round.
- Virtually free: `Gamma_t` acts on the tree `T_2` with finite stabilizers and finite quotient, so it is virtually free of finite rank. It is quasi-isometric to `T_2`, which has infinitely many ends, so it is not virtually cyclic, and the free subgroup is non-abelian. The same for `Gamma_x` and `T_1`.
- `L` is the kernel of `Gamma -> Aut(T_1)`, so it is normal in `Gamma` and lies in `Gamma_t`. `L ∩ F` is normal in `F`, has finite index in the infinite group `L`, so it is infinite. A nontrivial normal subgroup of a non-abelian free group is non-abelian. Correct.
- Finite conjugation orbits: for `g` in `Gamma_x`, `d(x, gwx) = d(gx, gwx) = d(x, wx)`. The elements of `L` with a given value at `x` form one coset of `L ∩ Gamma_x`, which fixes `(t,x)` and is finite. So `w` has finitely many conjugates under `Gamma_x`. Correct.
- The centralizer of `B = <u,v>` in `Gamma_x` is the intersection of two subgroups of finite index. Correct.

*Hypotheses.* None is missing. Both "infinitely many ends" are needed: if `T_1` is a line, `Z x F_2` acts with `L = F_2` and has no `F_2 x F_2`; if `T_2` is a line, take `F_2 x Z` with `L = Z`. Local finiteness, discreteness, cocompactness and the infinite kernel are all used.

**Item 2, by hand.** I derived the nine relations from the relators (for instance `azbz = 1` gives `az = zb`, and then `bz = za`). Then, letter by letter:
`aP = Pa`; `bP = Pb`; `cP`: `cx = zc`, `cz = xc`, so `cP = (zx)^2 c = P^-1 c`; `aQ = Qa`; `bQ = ycPy = yP^-1cy = Q^-1 b`; `cQ = ybPy = yPby = Qc`.
So `ab` fixes `P` and inverts `Q`, `ac` inverts `P` and fixes `Q`, and the squares commute with both. The even subgroup of `Z/2 * Z/2 * Z/2` is free of rank 2 on `ab, ac` (Euler characteristic `-1`). The reduced words quoted are reduced and different. All correct.

**Item 3, by hand.** I derived all 16 table entries from the four relators, their inverses and cyclic conjugates, and all 12 lines of the second table. All correct. So `x^3` and `y^3` centralize `a^2` and `(ab)^2`. `a^2` and `(ab)^2` do not commute in the free group `<a,b>`, nor do `x^3` and `y^3` in `<x,y>`.

**Item 4, all five groups.**
- `q = 2`: the source has `[Gamma_1^2 : finite residual] = 1`, so the simple group is `Gamma_1^2`. It contains `pi_1(S_R)`, of index 4 in `Gamma_R`. Direction and index are right.
- `q = 3`: the simple group has index 4, 4, 8, 8 in `Gamma_k^3`. Its intersection with the copy of `pi_1(S_JW)` has index at most 8 there, so at most 32 in `Gamma_JW`. Then F2. Direction and index are right.

**Independent computation** (`trees.py`, the referee's own script, not landed; 0.1 s). Letters act as maps on finite balls of the two trees. Checked: the corners fill `K_{3,3}` and `K_{4,4}`; the letters act by injective adjacency-preserving maps; all relators act trivially; all commutators fix the balls of radius 4 pointwise (46 vertices each for Radu, 161 each for Janzen--Wise) and the base pair; the non-commuting pairs do not; all displayed identities hold; wrong variants fail. The 53 x 53 products of words of length at most 3 in the two free groups are pairwise different. `f2f2_check.py` also runs and passes.

**The input of item 4.** I rebuilt all five complexes from the source and confirmed that the quotients of `Gamma_R` and `Gamma_JW` by their type-preserving subgroups embed in them locally convexly (`complexes.py`, the referee's own script, not landed; see the review of `janzen-wise-lattice-embeds-in-titz-witzel-lattices`). So for the five lattices `Gamma_i^q` the containment does not rest on the source's word.

## Flaws (all minor)

1. **Trust is not stated.** Item 4 depends on arXiv:2509.05054v2, for which arXiv lists no journal reference. That the finite residual has finite index for `q = 3` is a computer verification there, and the word "simple" also needs Lecureux--Witzel, arXiv:2605.06163. Neither the claim nor the proof says so. One sentence would do.
2. Item 1 uses without a name the theorem that a group acting on a tree with finite stabilizers and finite quotient is virtually free, and the Svarc--Milnor lemma for "as `T_2` has infinitely many ends". `Gamma_t` may invert edges, so one should subdivide or pass to index 2. Harmless.
3. Item 2 cites `radu-bmw-lattice-embeds-in-titz-witzel-kernel` for "`a,b,c` map the base vertex to its three neighbours in one direction". That claim states only simple transitivity and the presentation. The clause is in Example 3.3 and Proposition 3.4 of the source.
4. `x` is a vertex in item 1 and a generator in items 2 and 3.
5. Possible sharpening: the subgroups of item 2 already lie in `pi_1(S_R)`, and `a^2, (ab)^2, x^6, y^6` lie in `pi_1(S_JW)`. This gives explicit pairs in `Gamma_i^q`.

## Weakest point

Item 4 for `q = 3`: the finite index of the finite residual is a computer result of an unrefereed preprint that I did not recompute. I checked only that `H_1(Y_k^3)` has order 4, 4, 8, 4, which is consistent with the indices 4, 4, 8, 8. Items 1 to 3 are unconditional.

## Second round

I re-read the whole claim and the whole proof in their repaired form (2026-12-15).

- **Item 1, rewritten.** Correct. After subdivision there are no inversions and the quotient is finite, so `Gamma_t` is the fundamental group of a finite graph of finite groups, hence virtually free. The Svarc--Milnor lemma then gives infinitely many ends, so the free subgroup of finite index is non-abelian. The renaming of the vertex to `p` is consistent throughout, and `Gamma_p` acts on `T_1`, as stated.
- **Item 2, reference.** Example 3.3 and Proposition 3.4 of the source do contain the clause about the three neighbours. Correct.
- **Items 3 and 4** and all tables are unchanged.
- **Trust paragraph.** Correct, and it reports my check accurately: I rebuilt the five complexes and confirmed the embeddings, and I did not recompute the indices.

Flaws 1 to 4 of the first round are repaired. Two small remarks remain; neither affects the mathematics.

1. The Trust paragraph, like my own flaw 1, mentions a computer only for `q = 3`. For `q = 2` the source also uses one: that `Gamma_1^2` is its own finite residual (Section 4.2) is a calculation of 695 elementary steps, done by machine, with the intermediate words printed. I did not repeat it.
2. "Items 1 to 3 are unconditional" is true, but the proof takes the simply transitive actions of items 2 and 3 from claims that import the preprint. It is enough to add that the tables show it directly: each of the 9 (or 16) corners occurs exactly once, so the links are `K_{3,3}` (or `K_{4,4}`) and the universal cover is a product of two trees.

The verdict is unchanged.

**Closing line (2026-12-15).** Both small remarks above were taken up in the Trust paragraph. I have read the new text, and it is correct.
