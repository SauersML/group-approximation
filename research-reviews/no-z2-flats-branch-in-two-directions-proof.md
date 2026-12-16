VERDICT: correct
REVIEWER: ga-trees-ref-7
PROVER: ga-trees

The verdict is for the theorem and its proof. The text around the theorem contains one false sentence (F1) and one empty one (F3), and the root page has two overstatements (F2, F4). These must be corrected before the pages go anywhere; none of them touches the proof.

## What was checked, and how

By hand, statement first, then every line of the proof; the accepted companion claim was read, and only its part 2 is used. Source texts read: Wise 2005 (introduction, 4.1--4.14, 5.3--5.17) and Zinoviadis' thesis (lines 100--215 and bibliography entry 13).

**Statement.** `Omega(f)` contains `f`, is closed under limits, translations of the plane and `Gamma`. "Direction" must mean direction of a line, without sign. The hypothesis that angles are rational multiples of `pi` is really used (finiteness of `Theta`, hence of the types), and nothing beyond the stated hypotheses is needed of `X~`: local finiteness, a free, proper and cocompact action, unique geodesics.

**Section 0.**
- Image is a subcomplex: open and closed in each open 2-cell. The 1-skeleton of the tiling is connected, consecutive edges differ by multiples of `pi/q`, so `Theta` is finite. It passes to limits: if `g_n f(. + v_n) -> f'`, the vertices and edges of `f'` on a ball are limits of vertices and edges of the approximants, whose directions lie in a finite set.
- Types: finitely many images of `r`-discs centred at a vertex up to `Gamma`; for each, the map is fixed by the vertex, one edge at it, the direction of its preimage (in `Theta`, finite) and the orientation. Correct.
- Agreement set: closed and convex. With interior points, `P = f_1^{-1}(f_2(R^2))` is convex and `f_2^{-1} f_1` is an isometric embedding of `P` that fixes an open set, so it is the identity and `P = C`. So `C` is a convex union of closed cells, is the closure of its interior, and has boundary in the 1-skeleton. At most two sides per direction, so finitely many half-planes.

**Section 1.**
- The set of `t` with `D + tu` inside `C_n` is a closed interval, not all of `R`. At a finite end some half-plane constraint with normal not perpendicular to `u` is tight. A disc cannot be tangent to two different sides at one point, so `p_n` is interior to a side with direction `w_n != u`.
- `y_n` is an end of an edge contained in `C_n`, so it is a vertex of both tilings and `f_1^n(y_n) = f_2^n(y_n)`. One `g_n` serves both maps. Finitely many maps on each ball, then a diagonal subsequence.
- The limit is exactly a half-plane: on each ball `C(f_1*, f_2*)` equals `C_n - y_n` for large `n`; this lies in the closed half-plane bounded by the line through 0 of direction `w`, and contains discs of radius `n` tangent to that line at bounded distance from 0, whose union in the limit is the open half-plane. Both limits are in `Omega(f)`, with directions kept, because only translations of the plane and elements of `Gamma` are used.
- The case that `f` has no branching direction at all is covered (`u` arbitrary).

**Section 2.**
- Quadratic growth of `I`: pigeonhole over finitely many `R`-types. `g_y` exists by definition of the type and is unique by freeness. `f_y` is in `Omega(f)` and agrees with `f` on the disc of radius `R` about `y`; the claim applies to the pair `(f_y, f)`.
- `g_y` maps `f(l_y + y_1 - y)` to `f(l_y)`, both parallel to `L`, with the same direction. So `g_y L` is parallel to `L` with the same direction, `G` is a group, and `s` is a homomorphism to `R`.
- Not commuting: the commutator is `(id, h)` on `L x T`; the nearest point of `L x {h t}` to `(x, t)` is `(x, h t)`, so part 2 of the companion claim applies word for word.
- Commuting: `Gamma` is torsion-free, two elements of `A` generate a cyclic group unless `Z^2` appears, so `A` embeds in the rationals and the translation length is a constant times the absolute value. Discreteness, checked directly: translation length is invariant under conjugation, an axis can be moved to meet a fixed compact set `K`, and only finitely many elements move a point of `K` by at most a given amount. If `A` were not cyclic, lengths would accumulate at `0 = |1|`. `A != 1` because `g_y f(y_1) = f(y)`.
- `|y - y_1| = d(f(y_1), g_y f(y_1)) >= |g_y| = |m(y)| |c|` gives linear growth, against quadratic growth. The disc is centred at `y_1` rather than 0; harmless.

**Section 3.** Angles `pi/2`, four squares at each vertex, two edge directions, so the two branching directions are these two. Correct.

**Consistency test.** For (rose) x (circle) flats branch in one direction only and the group contains `Z^2`, as the theorem demands.

## Flaws, most serious first

**F1. False sentence about Wise** (`no-z2-flats-branch-in-two-directions.md`, Relation to known results): "... in square complexes with malnormal edge groups, where lines of one direction never branch."
Counterexample to the last clause: let `X` be the product of two roses with two loops. It is a compact directed VH-complex. Every edge group equals its vertex group, and `G` is malnormal in `G` by Wise's Definition 5.3 (the condition is on `x` in `G - H`, which is empty; also Definition 5.5 holds, every cycle has exactly one lift). So `X` is malnormal in the sense of Definition 5.7. Its universal cover is a product of two 4-valent trees, and flats branch along lines of both directions.
Proper edge groups do not help: take `F *_H (H x F_2)` with `H` malnormal of rank 2 in the free group `F`.
What Wise's Theorem 5.10 says is weaker: once the *trajectory* (the sequence of edge spaces crossed) is fixed, a vertical path of length at least `k` has at most one extension to a horizontal strip. So two flats *with the same trajectory* do not branch along a vertical line. Theorem 5.12 itself is for compact nonpositively curved VH-complexes that are *almost*-malnormal (Definition 5.8).
Suggested text: "Wise (..., Theorem 5.12) proved that flats are limits of periodic ones in compact VH-complexes with almost malnormal edge groups. In the malnormal case, two flats that cross the same sequence of edge spaces do not branch along a vertical line (Theorem 5.10)."

**F2. Hypothesis dropped** (`flat-closing-in-dimension-two.md`, What is known here): "in a counterexample every flat branches in at least two directions".
The question on that page is for all piecewise Euclidean metrics; the theorem is only for complexes whose angles are rational multiples of `pi`. The proof does not extend as it stands: with infinitely many edge directions there are infinitely many types, and directions `w_n != u` may converge to `u`. Add "if all angles are rational multiples of `pi`". The title of the claim has the same omission ("In a finite locally CAT(0) 2-complex without Z^2 in its group, every flat branches in at least two directions").

**F3. Empty statement** (`no-z2-flats-branch-in-two-directions.md`, What it rules out): "In particular, for tiles determined by any two adjacent sides, it cannot come from the known aperiodic shifts of finite type with a single nonexpansive direction."
There are no such shifts among these tiles. The thesis says on the same page (lines 165--170) that for tiles determined by any two adjacent sides both the horizontal and the vertical direction are nonexpansive unless the shift is horizontally or vertically periodic, and that the known example with one nonexpansive direction does not come from such a tile set. For other tile sets `X_T` is not locally CAT(0), and the theorem says nothing. Delete the sentence, or say: "For tiles determined by any two adjacent sides, that aperiodic tilings have two nonexpansive directions was known (Guillon, Kari and Zinoviadis, unpublished)."

**F4. "This would be a counterexample" is not justified by the listed conditions** (`flat-closing-in-dimension-two.md`, Attempt 4).
Under the listed conditions I can prove: `X_T` is locally CAT(0); flats exist; every flat is a union of disjoint unfolded `2 x 2` blocks (every tile has exactly one centre corner). What does not follow is that the blocks form *one grid*. The plane can be cut into `2 x 2` blocks with a fault line: along a vertical line the blocks on the right are shifted by one row against those on the left. This happens if colours `..., c_0, c_1, c_2, ...` on that line can be read as sides `(c_0,c_1), (c_2,c_3), ...` from the left and as `(c_1,c_2), (c_3,c_4), ...` from the right, for instance if some outer colour `c` is subdivided into `(c, c)`. Nothing listed forbids it, and such a flat is not an image under the substitution, so the halving argument of attempt 2 does not apply to it. Attempt 2 asks for "only one position for the grid of blocks"; attempt 4 lost this.
Repair: add the condition "no colour occurs both as the first and as the second half of a side" (first and second along the orientation). Then a fault line is impossible, since an edge on it would be a first half seen from one side and a second half seen from the other. With this condition I checked the rest: neighbouring blocks have equal pairs of half-sides, so the derived tiles fit; two derived tiles are not mirror images of each other across their common side, since otherwise the blocks would be; so the derived map is again a flat; every period lies in `2 Z^2` and can be halved for ever; so there is no `Z^2`.
It should also be said that inner colours do not occur on outer sides and that each tile has a fixed place in its block; "the link of the centre is the 1-skeleton of `S`" uses this silently.

**F5. Imprecise** (Attempt 3): "Two equal windows give two equal strips, and `Z^2` follows."
Two equal windows one above the other only make one strip periodic, which gives `Z`. Two equal windows *in the same row* give an element that moves a vertical line straight sideways, and then `Z^2` follows from part 2 of the companion claim. Write "Two equal windows in one row".

**F6. Imprecise** (Attempt 3): "Where a free horizontal signal crosses a free vertical one, the four combinations of the two signals give a torus of 4 squares."
True if the left and right sides of the crossing tile depend only on the horizontal signal and the lower and upper sides only on the vertical one. Then the tiles `q(a,b)` have sides `l_a, r_a, b_b, t_b`; the cells `(i,j)` in `(Z/2)^2` carrying `q(j,i)`, mirrored horizontally for `i = 1` and vertically for `j = 1`, form a torus, and at each vertex there are four different edges. It fails if, say, the right side depends on both signals, which is the case that matters when a vertical line hides a whole half-plane. State the condition on the sides; the conclusion "must not be independent at any tile" is then right. (If a free signal changes only its own column, `tilings-differing-in-a-strip-give-z2` already gives `Z^2` without any crossing.)

**F7. Small points.**
- Attempt 4: "every closed path of 4 edges bounds a square" needs "without backtracking". "its closed paths of length 4 are the possible blocks" holds only for paths through one vertex of each kind; the others are folded configurations.
- Attempt 4 does not say whether `S` exists. It does: take the product of two finite bipartite 4-regular graphs without 4-cycles, for instance two copies of the point-line graph of the projective plane of order 3.
- Attempt 4: with valences `m, n` there are `(m+n)V/2` edges and `mnV/4` squares, so equality holds exactly for `mn = 2(m+n)`: `(4,4)` and also `(3,6)`. "4-valent" is one of two choices.
- Statement: say that directions are taken without sign, and that "`f` branches" is about flats in `Omega(f)`, not about `f` itself.
- Proof, Section 1: one line is missing, that `Omega(f)` is closed under limits, translations and `Gamma` (used for `f_i^*` and `f_y`). "By convexity" before "does not contain all translates" is not needed.
- "What it leaves" (Attempt 3): "horizontal and vertical" is for square complexes only.

## Claims in item 2 that were checked and are right

- `S` has as many edges as squares: `V` vertices, 8 edges at each, 16 corners at each, so `4V` and `4V`.
- No flat folds along an inner line of a block: around the centre a flat gives an embedded 4-cycle of the link, which bounds a square of `S`, which has one vertex of each of the four kinds in cyclic order. A fold would give two vertices of the same kind.
- Attempt 5, the two finished searches: the encoding in `sat/cegar.py` was read; it asks only for necessary conditions, and the clauses that exclude a torus are used only for injective relabellings, so they are sound. The two negative answers were confirmed by an independent brute force (`ref7/small_check.py`, under 1 CPU second, no SAT solver): with 2, 2 colours and 3 tiles there are 10 tile sets with a substitution up to renaming, with 3, 3 colours and 4 tiles there are 2286, and each has a flat torus of circumference at most 3. So "not checked by a second program" can be replaced.
- The citation of Zinoviadis' thesis (bounded radii of expansiveness, at least two nonexpansive directions, unpublished work of Guillon, Kari and Zinoviadis) is accurate, and so is the arXiv number.

## Not checked

- The numbering II.6.10 and II.2.14 in Bridson--Haefliger was not looked up; the discreteness fact was proved directly above.
- The proof of the companion claim was read but not refereed again (it uses Ruane's theorem on centralizers).
- Novelty: no search was made.
- The three searches of attempt 5 that ran out of time; only the input files exist.
- Attempts 1, 2 and 6 and the older text of the root page, except where attempt 4 relies on attempt 2.
