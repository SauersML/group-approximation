VERDICT: correct
REVIEWER: op-convex-referee-23
PROVER: op-convex

*A fresh reader saw only the statement, the proof and the earlier proof [K4], and was given no opinion about them. The first verdict was "repairable", because of one gap in Case 2a. The gap was closed as the reader proposed, and the same reader then read the repaired version. Both reports follow, the second one first. The test script is not in the repository.*

# Second report, on the repaired version (the present text)

The repaired proof is correct and complete. The gap in Case 2a is closed, and I found no new error. I compared both files with their first versions line by line and checked every changed passage by hand. I also read the repaired proof once more from start to end. The exact computer test of the first round was not run again, because no claim that it tested has changed.

## The changed passages

**1. Case 2a, new paragraph "No side `S` of `K` contains `u` or `-u`": correct. It closes the gap.**

- `u` lies in `K`, because `p` lies in `G`, the lift of `K`. So `-u` lies in `-K`. `K` and `-K` are disjoint, because a proper face never contains `x` and `-x`.
- If `u` is in `S`, the lift of `S` contains everything in `P` over `u`, so it contains `p` and `-q`. It is mapped onto `S` and contains the segment `[p,-q]` in the direction of the projection, so its dimension is `1 + 1 = 2`.
- A 2-dimensional face of a 4-dimensional polytope lies in exactly two facets. Both would contain `p` and `-q`, but in Case 2a only `G` does.
- The paragraph uses only facts that are proved before it, so the argument is not circular.

**2. Case 2a, "So, by (e) and (g), the edges of `G` … are the lifts of the four sides of `K`": correct, in both directions.**

- An edge of `G` without `p` and `-q` also contains neither `q` nor `-p`, since these are not in `G`. By (e) it is the lift of an edge of `P'`, and this edge lies in `K`.
- The lift of a side of `K` lies in `G`. By the new paragraph the hypothesis of (g) holds, so this lift is an edge. It contains neither `p` nor `-q`, since the side does not contain `u`.
- So there are `4 + 4 + 4 = 12` edges and 6 vertices, hence 8 faces, all triangles. The rest of Case 2a follows as before.

**3. Case 2a, the two added reasons: correct.**

- `r_i ≠ -q`, because `[p,r_i]` is an edge and `[p,-q]` is not.
- `t_i ≠ -p`, because `[q,t_i]` is an edge and `[q,-p]`, the opposite of `[-q,p]`, is not. This is exactly what is needed for `-t_i ≠ p`. And `-t_i ≠ -q` holds by the definition of `t_i`.

**4. Section 2, the reason for `K = G(K) ∩ H`: correct.**

- Let `x` be a relative inner point of `K`. The smallest face of `P` that contains `x` meets `H` in a face of `Q` that contains `x`, so it contains `K`. So it is `G(K)`, and `x` is a relative inner point of `G(K)`, and then also of `G(K) ∩ H`.
- Two faces of `Q` with a common relative inner point are equal.

**5. Section 2, the facets `C ≠ ±B`: correct.**

- The vertices of `C` lie in `B` or `-B`. They do not all lie in one of the two, because `C` would then be equal to it. So `C` has points strictly on both sides of `H`.
- So `H` meets the relative interior of `C` and does not contain `C`. This gives dimension 2 for `C ∩ H`, and `C = G(C ∩ H)`. So different `C` give different facets of `Q`.
- The count of exactly 8 facets and the contradiction at the end (6 vertices against a triangle) are unchanged and correct.

**6. Section 3, `u ≠ 0`: correct.** If `u = 0`, then `p = λc` and `q = (2-λ)c` with `λ ≠ 1`, so one of the two factors is larger than 1. Since 0 is an inner point of `P` and `c` lies in the boundary, that point is outside `P`.

**7. The new name `n(F)`: correct and complete.** It replaces the number `q` everywhere in Sections 1 and 3, and the relation to [K4] is stated. In the repaired proof the letter `q` now means only the vertex, except in the remark that names the notation of [K4].

**8. The statement: correct.**

- `1 <= d <= 4` is right.
- The new sentence on the end `p` of `F` agrees with (b): the neighbours of `p` are `q` and the `r_i`, which lie in the 2-dimensional faces around `F`, and possibly `-q`.

## Nothing else was broken

- The comparison shows no changes other than those listed above. All other passages are word for word those that I checked in the first round.
- The new paragraphs do not change the numbering or the meaning of (a) to (g), (E1) to (E3), or any reference to them.
- The new reasons fit the actual bodies. For the prism over the octahedron with a vertical edge `F`, `u` is the centre of the square `K`, so it lies on no side. For the double pyramid over the cube, `u` does lie inside an edge of `P'`, but there two facets contain `p` and `-q`. So the new paragraph rightly applies only to Case 2a.

## Remaining gaps

None.

Two optional remarks on style:

- Case 1: the sentence "By (e), `a_i` and `a_j` are not adjacent" is true but not used, and can be deleted.
- Section 2: "a relative inner point of `K` is one of `G(K)` and of `G(K) ∩ H`" is easier to read as "a relative inner point of `K` is also a relative inner point of `G(K)` and of `G(K) ∩ H`".


# First report, on the version before the repair

VERDICT OF THE FIRST REPORT: repairable

The theorem is true as stated and the proof works. I found one real gap: in Case 2a, (g) is used without checking its hypothesis. Two added sentences close it. Everything else is correct; the remaining remarks are about wording.

I checked every step by hand. I also tested the claims of Sections 1 and 3 in exact arithmetic on the actual bodies (last section).

## The gap

**Place:** Section 3, Case 2a, paragraph "`G` is an octahedron", sentence "The edges of `G` that contain neither `p` nor `-q` are by (e) and (g) the lifts of the four sides of `K`."

**Problem:** (e) shows that such an edge is the lift of a side of `K`. For the converse, that all four sides lift to edges, the last sentence of (g) is used. That sentence is only about edges of `P'` that do not contain `±u`. Here `u` lies in `K` and is not a vertex of `P'`, but nothing in the text excludes that `u` is an inner point of a side of `K`. This is not an empty worry: in Case 2b, `u` does lie inside an edge of `P'`. The count of 12 edges and 8 triangles depends on it, and so does the rest of Case 2a.

**Repair:** Insert before that sentence: "No side `S` of `K` contains `±u`. The point `-u` lies in `-K`, which is disjoint from `K`. If `u` were in `S`, the lift of `S` would be a 2-dimensional face that contains `p` and `-q`; it would lie in two facets, and both would contain `p` and `-q`, but `G` is the only such facet."

## Section 0: correct

- `d = 2`: `2n + 1 = 9` gives `n = 4`, a parallelogram.
- `d = 3`: `2e + 3 = 27` gives `e = 12`, and the numbers of vertices and facets have the sum 14. Both are even and at least 6, so one of them is 6. Six vertices give the octahedron, six facets the cube by polarity.

## Section 1: correct

- With `f(P) = 81` and `f(P') >= 27`, Lemma 1 of [K4] gives `f(F)·q <= 27`. If equality holds, the three families have 27 members each and exhaust all faces.
- (E2): a face that meets `F` and not `-F` can only be in the first family, so it is one of the chosen faces `G(A,B)`, and its join with `F` is the proper face `B`.
- (E1): a face `G` with `G ∩ F = A` and `G ∨ F = B` meets `F`. It does not meet `-F`, because `B` is proper. So it is in the first family, and the pair `(A,B)` determines it.
- (E3): a face that meets both or neither of `F, -F` is in neither of the first two families, so it is a lift. This includes `P`, the lift of `P'`.
- The consequences are right: `3(2s+1) <= 27` gives `s <= 4`; polarity gives 2-dimensional faces with 3 or 4 vertices; `2e + 3 <= 27` gives `e <= 12` for facets and vertex figures.

## Section 2: correct, and the use of [K4] is legitimate

**All facets of `P` and `P°` have at most 11 edges.** In [K4], the bound `f(P) <= 80` enters Section 2 only through (1), and (1) is used only for two facts: every edge lies in exactly three facets (for `P` and `P°`), and `e <= 11`. Both are assumed here.

- I rederived (2) to (5). The two linear equations for `m_i - n_i` have determinant 3, so `m_i = n_i`.
- The first paragraph of Section 3 of [K4] (`n_5 >= 6`) uses only (2) to (4) and that the number of vertices is even.
- `6f_0 + 2n_5 = 80` and `n_5 >= 6` give `6f_0 <= 68`, so `f_0` is 8 or 10.
- `f_0 = 8` gives the cross-polytope, whose edges lie in four facets.
- For `f_0 = f_3 = 10`, the last paragraph of [K4] uses only `f_3 = 10`, type 5 and (2). It does not use `f(P) <= 80`.

**A facet `B` with 12 edges.**

- `B` has 8 triangles, 6 vertices and 27 faces. So at most `81 - 54 = 27` faces meet `H`, with `P` counted.
- `K = G(K) ∩ H` holds because a relative inner point of `K` is a relative inner point of both `G(K)` and `G(K) ∩ H`. The text states this without a reason.
- No vertex lies in `H`: if all neighbours of a vertex `w` in `H` were in `H`, then `P` would lie in `H`. An edge `[w,r]` that leaves `H` meets `H` only in `w`, and `G({w}) = {w}`, so the edge is a face that meets `H` and is not a `G(K)`. This contradicts the count.
- A facet `C ≠ ±B` has vertices in both `B` and `-B`. So it meets `H` and does not lie in it, and since `C = G(C ∩ H)`, the dimension of `C ∩ H` is 2. Different `C` give different facets of `Q`.
- The count is right. There are at most 8 such `C`, because `Q` has 6 or 8 facets, and the 8 triangles of `B` give 8 different ones. So there are exactly 8, and `Q` is an octahedron.
- `C` has three vertices in `B`, three in `-B` and only triangles as faces, so it has 12 edges. Exactly `3 + 3` of them lie in `±B`, and 6 cross `H` in 6 different points. So the triangle `C ∩ H` would have 6 vertices, a contradiction.

## Section 3, preparation: correct

- `u ≠ 0`, which the text uses silently (for example in `4 + 4 = 8`): otherwise `p`, `q` and 0 would lie on one line, and one of `p, q` would lie beyond the boundary point `c`.
- **`T_i` a triangle:** allowed, with `r_i = t_i`. No later step assumes the contrary without proof.
- **`r_i = t_j` with `i ≠ j`:** impossible, because `T_i ∩ T_j = F`. The text says only that the `r_i` are different and that the `t_i` are different, which is all it needs.
- **`r_i = -t_j`:** possible, and it happens in the examples. It is never excluded, and Case 2b uses it.
- (a): the `δ - 3` edges and `δ - 2` faces of dimension 2 all have the join `B_i`, since they lie in neither `T_i` nor `T_{i+1}`. (E1) gives `2δ - 5 = 1`.
- (b): the other end `r` of the edge is not `±q` or `-p`, so (E2) applies. The join is a `T_i` or a `B_i`, and (a) excludes `B_i`.
- (c), (d), (e), (f): correct. In (d) and (e) one uses that the image of the lift of `K` is all of `K`.
- (g): correct in Case 2. The vertices of `K` are not `±u`, so the facet has 3 or 4 vertices and is a tetrahedron over a quadrilateral. The edges over the two diagonals contradict (e).
- **Vertex figure of `p`:** it has the five vertices `q, r_1, …, r_4`, and `q` has degree 4 in it, with the triangles `q, r_i, r_{i+1}`. A 3-dimensional polytope with 5 vertices is a pyramid over a quadrilateral or a double pyramid over a triangle. So the rest is one quadrilateral or two triangles.
- **The list of cases is complete:** `[p,-q]` is an edge or not; in the first case `P'` is a cube or an octahedron; in the second the rest of the vertex figure is one quadrilateral or two triangles.

## Case 1: correct

- Octahedron: `4 + 4 = 8` vertices, so `P` is a linear image of the cross-polytope.
- Cube: the lift of `[u,a_i]` is the triangle `p, -q, a_i`. By (b), each of `p` and `-q` is adjacent to at most one `b_{ij}`. In the lift of `K_{ij}`, which has dimension 3 and 5 vertices, `b_{ij}` has at least three neighbours among `p, -q, a_i, a_j`, so `p` or `-q` is one of them. Three `b_{ij}` for at most two places is a contradiction.
- The sentence "By (e), `a_i` and `a_j` are not adjacent" is true but not needed.

## Case 2a: correct after the repair

- `G` is the only facet with `p` and `-q`, and `-G` is the only one with `q` and `-p`. So all `t_i` lie in `-G`, `r_i ≠ t_i`, and every `T_i` is a quadrilateral.
- `G` contains a segment in the direction of `c`, so `K` has dimension 2. It has the four different vertices `r_i`. (`r_i ≠ -q` because `[p,-q]` is not an edge.) So `P'` is a cube.
- With the repair, `G` has `4 + 4 + 4 = 12` edges, 6 vertices and 8 faces, all triangles.
- The order of the 4-cycle is right: the quadrilateral in the vertex figure of `p` has the order `r_1 r_2 r_3 r_4`.
- `B_i ∩ G` and `B_i ∩ (-G)` are the stated triangles. All vertices lie in `±G`, so `B_i` has exactly six vertices.
- By (c) and (g), the list `±G, ±B_1, …, ±B_4` is complete: 10 facets.
- `t_i = ρ(r_i)` and `ρ(-t_i) = -r_i` are right. The eight facets `±B_i` belong to the eight different triangles of `G`: four at `p` and four at `-q`. So the incidences of vertices and facets are those of the prism, and these determine the face lattice.

## Case 2b: correct

- `W` corresponds to the edge `r_1 r_3` of the vertex figure, so it has dimension 2. Its vertices are `p, w_1, -q, w_2` in this order, since `p` and `-q` are not adjacent.
- "Opposite vertices never lie in a common proper face" is used correctly each time: `t_2` with `B_1, B_2`; `t_4` with `B_3, B_4`; `t_1` with `T_1`; `t_3` with `T_3`; and `w_1, w_2` with `W`. So `t_1 = -w_2` and `t_3 = -w_1`.
- `P'` is an octahedron: in a cube, no vertex is adjacent to both a vertex and its opposite.
- The vertex lists of `G_1, G_2, B_1, …, B_4` are right. Each of these facets has five vertices and a quadrilateral face, so it is a pyramid.
- The list of the 12 facets is complete by (c) and (g).
- Linear algebra: `p, q, w_1, w_2` span exactly three dimensions, so there is one relation up to factors. `α + β = γ + ε`, `α + ε = β + γ` and `α + γ = β + ε` give `α = β = γ = ε`, so `p = q + w_1 + w_2`. The images `(1,1,-1), (1,-1,1), (-1,1,1)` have the sum `(1,1,1)`, and with their opposites they are all eight vertices of the cube. `w_3` is independent of them because the ten vertices span `R^4`.

## Section 4: correct

- Section 2 gives an edge in four facets for `P` or `P°`, and Section 3 applies to that body.
- In the prism case, the polar body `P_1` is centrally symmetric with 81 faces and 10 vertices, and it has an edge in four facets. Case 1 gives 8 vertices and Case 2a gives 12, so Case 2b holds.
- Polar bodies of linear images are linear images of the polar bodies, so the conclusion holds for `P` in all cases.

## The statement: correct

- The number of faces is multiplicative for products and unchanged for polar bodies, so every Hanner polytope has exactly `3^d` faces.
- The table is complete. In dimension 3, products give the cube, and its polar body is the octahedron. In dimension 4, segment × cube and square × square give the cube, and segment × octahedron gives the prism. The polar bodies are the cross-polytope and the double pyramid over the cube.

## Unclear places (none affects the proof)

1. Statement, "at most two vertices besides those that `F` forces": it is not said which vertices are forced. By (b), the neighbours of `p` are `q, r_1, …, r_4` and possibly `-q`. If `q` and the `r_i` count as forced, at most **one** is left. Suggested: "has no vertices besides those that `F` forces, except possibly `-q`".
2. The letter `q` is both a number (Section 1, and "`f(F)·q = 3·9`" in Section 3) and a vertex, in Section 3 within a few lines. Rename the number.
3. Section 2: give the short reason for `K = G(K) ∩ H` and for "`C ∩ H` is a facet of `Q`" (see above).
4. Section 3: say once that `u ≠ 0`.
5. Case 2a: say that `r_i ≠ -q` and `t_i ≠ -p` because `[p,-q]` is not an edge.
6. Statement: write `1 <= d <= 4`.

## Test on the actual bodies

I tested, for every edge in four facets and with both choices of `p`, on the standard body and on one skew linear image: (E1), (E2), (E3), `f(P') = 27`, (a) to (g), and the main claims of the cases (number of vertices, complete list of facets, `u` on no side of `K` in Case 2a, `p = q + w_1 + w_2` in Case 2b). All of them hold.

| body | edges in four facets | case |
|---|---|---|
| cross-polytope | all 24 | 1, `P'` an octahedron |
| prism over the octahedron | the 6 vertical ones | 2a, `P'` a cube |
| double pyramid over the cube | the 12 edges of the cube | 2b, `P'` an octahedron |
| cube | none | only through its polar body |

By hand, in coordinates:

- **Prism:** `p = (e_1,1)`, `q = (e_1,-1)`, `c = (e_1,0)`. `P'` is square × segment, and `u` is the centre of the top square, so it lies on no side.
- **Double pyramid:** `p = (1,1,1,0)`, `q = (1,1,-1,0)`, `w_1 = (1,-1,1,0)`, `w_2 = (-1,1,1,0)`, `w_3 = (0,0,0,1)` up to sign. `p = q + w_1 + w_2` holds, and `u` is the midpoint of the edge `[w_1,w_2]` of `P'`.
- **Cross-polytope:** `p = e_1`, `q = e_2`. `P'` is the octahedron with the vertices `±u, ±e_3, ±e_4`, and `[e_1,-e_2]` is an edge.

No body satisfies the assumption of Section 2, so that section was checked by hand only.
