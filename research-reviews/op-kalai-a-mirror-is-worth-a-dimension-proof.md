VERDICT: correct
REVIEWER: op-convex-referee-21
PROVER: op-convex

*A fresh reader saw only the statement and the proof, and was given no opinion about them. The gaps 1 to 8 listed at the end were repaired after this reading. The reader has not seen the repaired text. The short program that the reader mentions is not in the repository.*

The proof proves all four parts, the dimension 5 paragraph, the example and the paragraph on mirrors that share a plane. I found no error in the argument. There is one missing sentence (gap 1) and one ambiguous phrase in the statement (gap 2); both take one line. The rest are small points of wording.

External results that are used and that I did not re-prove: Kalai's bound for d <= 4 (Sanyal–Werner–Ziegler), standard facts on face lattices and polarity, the classification of finite reflection groups and which of them contain -1, and Steinberg's theorem on stabilizers. I did not open the cited papers, so I did not check the citations themselves (section names, who proved what first).

# What I checked

## Notation and facts
- `dim F + dim F* = d-1`, `f(P/F) = f(F*)`, `f(P°) = f(P)`: right with the conventions of the statement (nonempty faces, F counted in `f(P/F)`, P counted in `f(P)`). The nonempty faces of F* correspond to the proper faces of P that contain F, with F* matching F.
- Fact A: the interval [A,B] is the lattice of a polytope of dimension dim B - dim A - 1. I checked the sketch of the complement. The image of F is a vertex v, because a functional whose maximum face is F factors through the projection. The preimage G of a facet K not containing v misses F. A proper face containing G and F would project to a proper face containing K and v, which is impossible. The two extreme cases need the empty face: F = A gives G = B, and F = B gives G = A.
- Fact B: right, because a proper face lies in the boundary.

## Part 1
- `c` is in F by convexity, so `c ≠ 0`, and `F ∩ (-F)` is empty by Fact B. The parts "F only", "-F only", "both or neither" are disjoint and cover all faces, and P itself is in the belt. `G -> -G` exchanges the two ends.
- Upper end: the pairs (A,B) number `f(F)·f(P/F)`. G determines A = G ∩ F and B = G ∨ F, so different pairs give different G. G meets F because A is nonempty. G misses -F, since x in G ∩ (-F) gives x and -x both in the proper face B. This does not use the symmetry of F.
- Belt: different faces K of π(P) have different preimages. For proper K the functional y satisfies `<y,c> = 0`, and x -> x-2c maps F to -F and keeps `<y,x>`; x -> x+2c goes back. So each such G meets both or neither. K = π(P) gives P.
- `π(P)` has dimension d-1 and is centrally symmetric.
- Polar version: `f(F*) = f(P/F)`; the proper faces of P° containing F* correspond to the nonempty faces of F, so they number `f(F)`; and the projection of P° to `y^⊥` is the polar of `P ∩ y^⊥` inside `y^⊥`, where 0 is an interior point. The product and the last term are as claimed.
- "Every vertex, edge, facet and face of dimension d-2": F* is a point for a facet and a segment for dimension d-2. Right.
- Direct facet version: `y^⊥` is the parallel hyperplane through 0 and the three families are disjoint. See gap 5 for the missing half sentence.
- d = 1: 3 = 2·1·1 + 1. Right.

## (S), lower dimensions, Lemma
- (S): 2·3^{d-1} + 3^{d-1} = 3^d. Right.
- The prism has 3·f(Q) faces, so the bound goes down one dimension at a time.
- Lemma: `-s` fixes e, is -1 on `e^⊥`, and preserves P, P°, F and F*. So F is symmetric about te, which lies in F, and then F* lies in `<e,y> = 1/t` and is symmetric about e/t. `<y - e/t, x - te> = 1 - 1 - 1 + 1 = 0`. The dimensions add to d-1, so `L + L* = e^⊥`. The projection is the section because (x+s(x))/2 is in P. Also right for d = 1, where L = L* = 0.

## Part 2
- Mirror: `f(F) >= 3^k` and `f(F*) >= 3^{d-1-k}` for every k from 0 to d-1, so the product is at least 3^{d-1}.
- Symmetric facet: `3^{d-1}·1`.
- Converse: the prism over Q has both properties, so each of the two later statements gives the first. d = 1 is fine.

## Part 3
- Each of the five conclusions follows from part 2 for P, part 2 for P°, or (S). The bound for a vertex holds even with the vertex itself counted among its proper faces.

## Dimension 5
- A 3-dimensional face is a face of dimension d-2, so F* is a segment and `f(P/F) = 3` (F and two facets).
- v + e + f_2 + 1 = 2e + 3, so e >= 12 gives at least 27 faces, and 27·3 = 81 = 3^4. Hence at least 243.
- One mirror, one symmetric facet, and one facet with at least 81 faces also follow.

## Part 4
- Base d <= 4, including d = 0: right. For d >= 5, m >= d-4 >= 1.
- `s_j` fixes e_1, so it preserves P, P°, F, F*, both centres, L and L*. From u + v -> -(u+v) and L ∩ L* = 0 one gets s_j(u) = -u and s_j(v) = -v. The -1 space of s_j is the line of e_j, so u and v are parallel to e_j and orthogonal, and one is 0.
- If e_j is in L, then s_j restricts to a reflection of L with mirror `e_j^⊥ ∩ L`, and acts trivially on L*, and the other way round. So a mirror is used for exactly one of F and F*, and p + q = m-1 is right.
- k-p >= 0 and (d-1-k)-q >= 0, because orthonormal vectors in a space are at most as many as its dimension. The sum is d-m <= 4, so each is at most 4. The induction applies because k and d-1-k are at most d-1.
- Small cases: F a point (k = 0, p = 0, F* of dimension d-1), F a facet (F* a point, q = 0), dimension 1: all covered by the base.
- The section has dimension d-1 and m-1 mirrors, with the same difference d-m. Right.

## Defects and mirrors that share a plane
- A_n: floor((n+1)/2) = n - floor(n/2) for both parities. A_1 gets 0, in agreement with -1 being in A_1.
- D_n: 2·floor(n/2). A_3 = D_3 and A_2 = I_2(3) give consistent values. E_6 has four perpendicular roots. The groups with defect 0 (A_1, B_n, D_n with n even, E_7, E_8, F_4, H_3, H_4, I_2(p) with p even) do contain -1.
- The induction with Steinberg's theorem is right. The stabilizer of e need not be irreducible, but the claim is stated for all reflection groups containing -1. If n >= 1 then -1 ≠ 1, so there is a mirror.
- The ranks add to d - dim U, so there are at least d - dim U - (defects) >= d-4 perpendicular mirrors, and part 4 applies.
- For dim U = 2 the defects may add to 2. The list (one or two of defect 1, or one of A_4, A_5, E_6) is right.

## Numbers in the pictures
- Cube 9+9+9: top square 4+4+1; belt 4 edges, 4 squares, the cube. Octahedron: vertex 1+4+4; belt 4 vertices, 4 edges, P. Both 27.
- Sanyal's example: 8 vertices, 14 edges, 8 facets (four trapezoids ±y±z = 1, four triangles ±x±y = 2) and P give 31. The section z = 0 is the hexagon with vertices (±1,±1), (±2,0), 13 faces. 31 < 39. The highest face is the edge from (-2,0,1) to (2,0,1), in the two facets ±y+z = 1. 2·3·3+13 = 31.

## Attempts to break it
By hand:
- Hexagonal prism, F a hexagon: 2·13+13 = 39, exact. F a side square: 18+9 = 27 <= 39.
- Hexagonal double pyramid, F an apex: 2·13+13 = 39, exact.
- Pentagonal antiprism, F a pentagon: 2·11 + 21 (decagon) = 43, exact.
- Cube, F a vertex: 2·7+13 = 27, exact.
- 24-cell, F an octahedron: 2·27 + 51 (cuboctahedron) = 105 <= 241.

By a short program with exact fractions (`t.py` in this folder, 2.7 seconds):
- It tests both versions of the inequality, the count of the upper end and, for symmetric F, the count of the belt.
- All faces were tried for: segment, hexagon, cube, octahedron, hexagonal prism and double pyramid, pentagonal antiprism, Sanyal's example, and seven random 3-dimensional polytopes.
- Only a random sample of faces was tried in dimension 4: 20 of 80 for the cross-polytope, 20 of 92 for the double pyramid over Sanyal's example, 15 each for two random polytopes, and 6 of 240 for the 24-cell.
- No violation. The cube and the octahedron give equality for every face that can be used.
- The largest numbers of perpendicular roots for A_1 to A_6, D_3 to D_6 and E_6 agree with the defects.
- Part 4 in dimension 5 and higher was checked by hand only.

# Gaps and unclear sentences (all minor)

1. **A mirror must pass through 0** (statement, definition of a mirror; proof, Lemma, "the hyperplane e^⊥"). The definition allows any hyperplane, and the Lemma assumes that it contains 0. Repair: "A reflection that maps P to itself fixes its centre of mass, which is 0, so every mirror contains 0."

2. **"If the mirrors share a plane"** (statement, last paragraph). This must mean that U is exactly a plane, dim U = 2. If the mirrors share a space of dimension 3, they also share a plane, but then the defects may add only to 1 and the list is too generous for part 4. Repair: "If U is a plane".

3. **Fact A, extreme cases** (proof, Fact A). Say that F = A gives G = B and F = B gives G = A, or that the empty face counts as the facet of a point.

4. **"so each of the three parts has at least 3^{d-1} faces"** (statement, "The idea"). This holds only if Kalai's bound is known in the smaller dimensions, or with the mirrors of part 4. Add "if the bound is known in smaller dimensions".

5. **Direct facet version** (proof, end of part 1). "Three disjoint families" does not yet say that the third has at least `f(P ∩ y^⊥)` members. Add: "each face K of the section is G ∩ y^⊥ for the smallest face G of P that contains K, so different K give different G."

6. **"The spaces L and L* of the differences"** (proof, Lemma). The differences span L; they do not form a space. Write "the linear spans of the differences".

7. **Defects, last step** (proof). "One goes on by induction" could say that the stabilizer of e acts on `e^⊥` as a reflection group of rank n-1 that contains -1 and is perhaps reducible, and that the induction starts at n = 0.

8. **Known facts used without a source** (proof, "The defects"). That all remaining irreducible groups contain -1 comes from the classification. A reference would help.
