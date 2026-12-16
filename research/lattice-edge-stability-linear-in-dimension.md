---
rg: 2
id: lattice-edge-stability-linear-in-dimension
kind: claim
title: A finite set in Z^d with almost minimal edge boundary is a cube up to 8 d sqrt(eps) of its size, the order d is right (so the conjectured order sqrt(d) is not), and the exact constant as eps tends to 0
---
Setting. For a finite nonempty S in Z^d, d >= 2, let ∂S be the set of edges of the lattice (pairs at distance 1) with exactly one end in S. The edge-isoperimetric inequality says |∂S| >= 2d |S|^((d-1)/d), with equality for cubes. A cube is a product of d intervals of Z of the same length. Define the excess ε = ε(S) >= 0 by

    |∂S| = (1+ε) 2d |S|^((d-1)/d).

**Theorem 1 (upper bound, all d, all ε).** There is a cube C with |S Δ C| <= 8 d sqrt(ε) |S|.

**Theorem 2 (the order d is right).** Let d = 2h be even, and S = [a]^h x [b]^h with b = (1+φ)a, 0 < φ <= 1/h. Then ε(S) <= φ²/8, and for every cube C

    |S Δ C| >= (1 - (1+φ)^(-h)) |S| >= (d/sqrt 2) sqrt(ε) |S|.

**Theorem 3 (the exact constant for small ε).** Let c_d = sqrt(4 d floor(d/2)); so c_d = sqrt(2) d for even d and sqrt(2d(d-1)) for odd d. For each d there is K_d such that every S has a cube C with

    |S Δ C| <= (c_d sqrt(ε) + K_d ε) |S|,

and c_d cannot be lowered: for h = floor(d/2) and S_m = [m²]^h x [(m+1)²]^h x [m(m+1)]^(d-2h) one has ε(S_m) = h/(d m(m+1)) exactly, and min_C |S_m Δ C| / (sqrt(ε) |S_m|) -> c_d as m -> infinity.

Theorems 1 and 2 are proved from scratch (Shannon entropy and Pinsker's inequality). Theorem 3 also uses the published linear stability of the Loomis-Whitney inequality (Corollary 3 of the paper named next).

What this answers. Ellis, Friedgut, Kindler and Yehudayoff (Geometric stability via information theory, Discrete Analysis 2016:10, https://arxiv.org/abs/1510.00258v4) prove |S Δ C| <= 72 d^(5/2) sqrt(ε) |S| (Theorem 8). They conjecture that the factor can be improved to c' sqrt(d) with an absolute constant c' (Conjecture 21), which would be sharp for the boxes [a]^(d-1) x [b]. This conjecture is false for every large d, whatever c' is: Theorem 2 contradicts it for every even d > 2c'², and the sets S_m of Theorem 3 for every d > 1 + c'²/2, odd or even, with ε as small as one likes. The reason: for the same excess, a box with half of its sides stretched is about sqrt(d) times further from every cube than a box with one side stretched. By Theorem 1 the right factor is of order d.

A fair comparison. The printed factor 72 d^(5/2) is not the best that their own Corollary 3 can give. Together with the inequality between the means it gives |S Δ C| <= K (d sqrt(ε) + d^4 ε) |S| with an absolute constant K (Section 6 of the proof page): so order d for ε <= d^(-6), and order d² for all ε. What Theorem 1 adds is order d for every ε, with one explicit constant and a proof that does not need Corollary 3.

Continuous form. Let E be a measurable set in R^d with 0 < |E| < infinity whose perimeter for the l^1 norm of the normal is (1+ε) 2d |E|^((d-1)/d). Then some axis-parallel cube C satisfies |E Δ C| <= 8 d sqrt(ε) |E|, and some cube of volume |E| satisfies it with 16 in place of 8. So in the anisotropic isoperimetric inequality whose extremal shape is the cube, the deficit is at least A(E)²/(256 d²), A(E) being the usual asymmetry index, for all sets and not only convex ones.

Earlier work.
- D. Harutyunyan (https://arxiv.org/abs/1604.04302v4) compares a cube with a box that has half of its sides stretched, and concludes that the constant C(n) in the quantitative anisotropic isoperimetric inequality for convex bodies is at least of order n². This is the example of Theorem 2 (displays (3.32) and (3.33) there, used for the Brunn-Minkowski inequality, without mention of the lattice or of Conjecture 21). Once the edge boundary of this box is computed, the failure of Conjecture 21 follows in a few lines; so that half of the answer is close to print, and the new half is the upper bound of order d. Harutyunyan conjectures that order n² is right for all pairs of convex bodies (Conjecture 1.4) and proves n^6, or n^5 for centrally symmetric sets. Theorem 1 gives order n² when the extremal shape is a cube.
- T. Austin (https://arxiv.org/abs/1809.10272v4, Lemma 4.13) proves that the total correlation of n random variables is at most n-1 times their dual total correlation. Section 1 of our proof uses this inequality.
- B. Kloeckner (https://arxiv.org/abs/0907.4945) treats d = 2 for domains bounded by a Jordan curve and finds the sharp constant there; it is c_2 = sqrt 8 in our normalisation. Theorem 3 agrees.
- B. Barber, J. Erde, P. Keevash and A. Roberts (Isoperimetric stability in lattices, https://arxiv.org/abs/2007.14457v2) prove stability for general generating sets of Z^d, with a new proof for the present case. Their concluding remarks repeat the conjecture O(sqrt d) and ask for the dependence on d; they give no evidence for or against it.
- E. Mainini and B. Schmidt (https://arxiv.org/abs/2003.01679) study sets with exactly minimal boundary for their size.
- A. Figalli, F. Maggi and A. Pratelli (Invent. Math. 182, 2010) prove the inequality for all extremal shapes and all sets, with a constant that is a larger power of the dimension.
We found no earlier proof of the order d, and no paper that says that Conjecture 21 is false. Searched on 2026-12-16: the open web, for stability of the edge boundary in Z^d, for the Wulff inequality with a cube, for Loomis-Whitney stability, and for the names above; the citation lists of arXiv 1510.00258, 1604.04302 and 2007.14457 (27, 9 and 9 entries); and the 34 citing papers that are on arXiv, by text search, not read in full. Citing papers without an arXiv version were not seen.

## Open

- Their Conjecture 20, on uniform covers. Its special case for the Loomis-Whitney inequality is |S Δ B| <= c (d-1) ε |S| for a box B, with an absolute constant c. Nothing here bears on it, because Pinsker's inequality loses a square root there.
- Does Theorem 1 hold with sqrt(2) d in place of 8d for all ε, not only as ε -> 0 for fixed d? For boxes the leading term suggests it.
- The plane, for large excess. If the square must have the same area as the set, rectangles are not always the worst sets: four equal squares far apart have ε = 1 and distance at least 3/2 (in units of their total area) from every square of the same total area, and the rectangle with the same least distance (sides 4 and 1/4) has ε = 9/8. Where is the change? Partly answered in plane-four-squares-overtake-rectangle: the change is at ε = 0.99545, for unions of rectangles whose components fit into unit strips or have area at most 1/2. For all sets the exact bound is proved there for ε < 1/4.
