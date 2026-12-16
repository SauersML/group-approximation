---
rg: 2
id: loop-opens-in-two-sheets-iff-empty-regions-are-even-proof
kind: route
title: Give the two visits at each crossing two different sheets; an empty region allows this with two sheets if and only if its number of corners is even
target: loop-opens-in-two-sheets-iff-empty-regions-are-even
requires: []
---

Notation as in the claim. `G` is the graph formed by the curve: its vertices are the crossings, each of valence 4, and its edges are the pieces of `a` between crossings. The curve `a` runs through each edge once and *visits* each vertex twice.

A covering of `G` with sheets `1, ..., d` is given by a permutation for each edge, which says how the sheets over its start are joined to the sheets over its end. It extends over a region that is a disc if and only if the permutations around its boundary multiply to 1. It extends over every region with a puncture, because such a region can be deformed, with the puncture removed, onto its boundary together with a graph.

A closed lift of `a` to such a covering assigns a sheet to each visit. It has no crossings if and only if at each vertex the two visits lie in different sheets.

## 0. Tight drawings

Choose a hyperbolic metric on `S`. The lifts of `a` to the hyperbolic plane are lines with two ends at infinity, or `a` is homotopic into a puncture; in the second case `a` is simple, as it is not a proper power, and a tight drawing has no crossings, against our assumption. Two lifts are *linked* if their ends separate each other. Linked lifts cross in every drawing. If `a` is a geodesic, moved a little if there are triple points, then linked lifts cross once, other pairs do not cross, and no lift crosses itself. So the least number of crossings is the number of linked pairs up to deck transformations, and a drawing is tight if and only if each linked pair crosses exactly once, no other pair crosses, and no lift crosses itself.

**(0.1)** *A closed lift `a'` of a tight curve `a` to a covering is tight.* The lifts of `a'` to the plane are some of the lifts of `a`. And `a'` is not a proper power, because `a` is not.

So for a tight curve `a`: a closed lift `a'` is homotopic to a curve without crossings if and only if it has no crossings.

## 1. Two sheets

Choose a starting point on `a`. A closed lift without crossings to a covering with two sheets gives each visit a label in `Z/2`, and the two visits at each vertex have different labels. Conversely, let such labels be given. For an edge `e` let `c(e)` be the label at its start plus the label at its end. Join the sheets over `e` without change if `c(e) = 0` and with an exchange if `c(e) = 1`. This is the only covering of `G` with two sheets in which the lift of `a` has these labels.

**(1.1)** *The sum of `c` around a region is the number of its corners modulo 2.* Follow the boundary of the region. The sum of `c` over its edges is the sum over its corners of the labels of the two visits that meet there: at a corner one side belongs to one visit and the next side to the other visit, because the two passages of the curve through a crossing cross each other. Each corner contributes 1.

So the class of `c` in `H^1(G; Z/2)` does not depend on the labels. The covering extends to `S` if and only if this class comes from `H^1(S; Z/2)`. By the exact sequence of the pair `(S,G)` this holds if and only if its image in `H^2(S,G; Z/2)` is 0. This group is the direct sum of one group `Z/2` for each empty region and 0 for each region with a puncture, and the image is the sum of `c` over the whole boundary of the empty region, in all its components. By (1.1) it is the number of corners modulo 2.

If all these numbers are even, the covering exists, and `a` comes apart in two sheets. (The covering is connected, because in a trivial covering the lift would have crossings.) If `a` is tight and comes apart in two sheets, then by (0.1) a closed lift has no crossings, so its labels are as above, the covering is given by `c` and extends to `S`, and all numbers are even. As `a` is tight with a crossing, `D(a) > 1`.

## 2. Three sheets

Give each visit a sheet in `{1,2,3}`, different for the two visits at each vertex. Let `E` be an empty region, a disc with `k >= 2` corners. Colour its sides with three colours so that sides that follow each other have different colours; this is possible for every cycle of length at least 2. Take `E x {1,2,3}` as covering of `E`, and let the lift of a side of `E` run in the sheet of its colour. At a corner of `E` at the vertex `v` join the sheets of `E` to the sheets over `v` by a permutation that carries the colours of the two sides to the sheets of the two visits to which they belong. This is possible, because two different sheets go to two different sheets. Now a side `e` of `E` has a permutation: from the sheets over its start through `E` to the sheets over its end. It carries the sheet of the visit at the start to the sheet of the visit at the end. The product around `E` is 1. By hypothesis there is a region with a puncture on the other side of `e`. So `e` lies only once on the boundary of an empty region, and there is no second condition. For edges that are not sides of empty regions take any permutation with the right value. The covering extends to `S`, and `a` has a closed lift without crossings. If the covering is not connected, take the component that contains this lift; the same holds in section 3.

## 3. Depth

For an empty region `E` let `h(E) >= 1` be the least number of sides that must be crossed to reach a region with a puncture, and choose a side `f(E)` whose other side is a region `P(E)` with `h(P(E)) = h(E) - 1`, where `h = 0` for regions with a puncture. Then `f(E)` lies once on the boundary of `E` and once on that of `P(E)`, and different empty regions have different sides `f(E)`.

Let `K` be `G` together with all empty regions. `S` can be deformed onto `K` with a graph attached, so `pi_1(K)` is a free factor of `pi_1(S)`, and every covering of `K` extends to `S`.

Let `A` be the covering of `K` that belongs to the subgroup generated by `a`, and `a'` the closed lift of `a` to `A`. *The two visits at a vertex are different points of `a'` in `A`.* Otherwise the piece of `a` between the two visits would be a loop that represents a power of `a`. Then the two lifts of `a` to the hyperbolic plane that cross there would be equal, but in a tight drawing no lift crosses itself.

Let `X` be the smallest subcomplex of `A` that contains `a'` and has the following property: if a lift of a side `f(E)` lies in `X`, then the lift of `E` next to it lies in `X`. Let `N(E)` be the number of lifts of `E` in `X`, and `N = 0` for regions with a puncture. Each lift of `E` in `X` was added because of its side over `f(E)`. This side lies in `a'`, which happens once, or it belongs to a lift of `P(E)` in `X`. So `N(E) <= 1 + N(P(E))`, and `N(E) <= h(E) <= h`. In particular `X` is finite. A vertex of `X` over a vertex `v` of `G` is one of the two visits or a corner of a lift of an empty region. As `v` has four corners, `X` has at most `d = 2 + 4h` vertices over `v`.

*Completion.* For each `v` add points to the vertices of `X` over `v`, so that there are `d`. For an edge `e` the lifts of `e` in `X` give an injective partial map between the points over its start and over its end, since `A` is a covering. If `e` is not of the form `f(E)`, extend it to a bijection in any way. For the edges `f(E)` go through the empty regions in the order of decreasing `h(E)`. The other sides of `E` are not of the form `f(E')`, or they are `f(E')` with `P(E') = E`, so `h(E') = h(E)+1`, and their bijections are already chosen. Let the bijection of `f(E)` be the one for which the product around `E` is 1. It agrees with `X`: if a lift of `f(E)` lies in `X`, then the lift of `E` next to it lies in `X`, with all its sides. So we get a covering of `K` with `d` sheets that contains the vertices of `X` as different points, and in it `a'` is a closed lift of `a` without crossings.

## 4. Spirals

**(4a) Drawing.** Let the spiral run counterclockwise from the inner end on the positive x-axis, `m` times around, to the outer end on the positive x-axis, with growing distance from the centre, and then straight back along the axis. Let `r_0 < r_1 < ... < r_m` be its places on the positive x-axis. The segment crosses the spiral at `r_1, ..., r_(m-1)`, and there are no other crossings. The turn from `r_(m-i)` to `r_(m-i+1)`, closed by a piece of the axis, is a simple loop `c_i` that encloses the rings `i, i+1, ..., m`. We may move the points inside their rings to the negative x-axis.

**(4b) It is tight.** Let `b` be any curve homotopic to `a` on `S`. A point in ring 0 and a point in ring `m` have winding numbers with respect to `b` that differ by `m`. Winding numbers of neighbouring regions differ by 1, so `b` has at least `m+1` regions. A connected graph on the sphere whose vertices have valence 4 has two regions more than vertices. So `b` has at least `m-1` crossings. (If it has no crossing, there are two regions, and `m = 1`.) The curve `a` is not a proper power: `pi_1(S)` contains a free factor with basis `c_(w_k), ..., c_(w_1)`, and `a` is the product of `k >= 2` powers of these different basis elements.

**(4c) Sheets.** A covering of `S` with `d` sheets gives a permutation of the sheets for each `c_i`, if we identify the sheets along the segment. If the rings `i, ..., j-1` are empty, `c_i` and `c_j` are homotopic and have the same permutation. For the rings `w_1, ..., w_k` the permutations can be prescribed freely. Let the lift of `a` run along the segment in the sheet `s`. Let `t_j` be its sheet at `r_j` on the spiral. Then `t_0 = s`, `t_(j+1) = c_(m-j)(t_j)`, and the lift is closed if and only if `t_m = s`. It has no crossings if and only if `t_j != s` for `0 < j < m`. By 0 this decides whether `a` comes apart.

**(4d) Lower bound.** Let `p = w_k - w_(k-1)`. The first `p` turns belong to the same permutation `u`, and `p < m`. So `u^j(s) != s` for `1 <= j <= p`, and `d >= p+1`. Let `q = w_1 - w_0`. The last `q` turns belong to the same permutation `v`, and `q < m`. The sheets `v^(-j)(s) = t_(m-j)`, `1 <= j <= q`, differ from `s`, and `d >= q+1`.

**(4e) Upper bound.** Let `d = 1 + max(p,q)`. Let `u` be a cycle of length `d`, and `t = u^p(s)`. As `0 < p < d`, `t != s`. Let `v` be a cycle of length `d` with `v^q(t) = s`; it exists, because `0 < q < d` and `t != s`. Then `v^j(t) != s` for `0 <= j < q`. For `k >= 2` the elements `c_(w_k)` and `c_(w_1)` are different basis elements; let their permutations be `u` and `v`, and let all others be 1. Then the sheets are `s, u(s), ..., u^p(s) = t`, stay at `t` in the middle, and run through `v(t), ..., v^q(t) = s`. So the conditions in (4c) hold.

**(4f) No points in between.** Now all `c_i` are homotopic to one simple curve `c`, and `a` is homotopic to `c^m`. So 0 does not apply. Let `u` be the permutation of `c` in a covering, and `l` the length of its cycle through `s`. The lift of `a` is closed if and only if `l` divides `m`, and then it is homotopic to the power `m/l` of a simple closed curve that covers `c`. This curve is not homotopic to a point, since `c` is not, and a power of it with exponent at least 2 is not homotopic to a simple curve. So `l = m`, hence `d >= m`, and a cycle of length `m` works.

## 5. A loop inside a loop

Take the spiral of item 5. Its end gaps are `1 - 0` and `m - (m-1)`, so item 4 gives 2. The segment passes the outermost crossing `r_(m-1)` on its way inwards. The part of the curve from there to `r_0` and along the first `m-1` turns back to `r_(m-1)` is a loop, and it is a spiral with `m-1` turns. The rings 0 and 1 of the large spiral lie outside its last turn and have winding number 0 for the small one. The rings `m-1` and `m` have winding numbers `m-2` and `m-1`. So the small spiral has points exactly in its rings 0, `m-2` and `m-1`, and item 4 gives `1 + max(m-2, 1) = m-1`.

## 6. The family on closed surfaces

Let `P` be an open neighbourhood of `x`, `y` and the arc between them, a sphere without three closed discs. In it `a` is the spiral with `m = n+1` turns and points in the rings 0, 1 and `m`: the first `n` turns run along `x`, the last one along `y`. The boundary curves of `P` are `x`, `y` and a third curve `z`. None of them is homotopic to a point in `S`: `z` would bound a disc only if `y` were homotopic to `x`. So `pi_1(P)` is a subgroup of `pi_1(S)`, and each component of the preimage of `P` in the hyperbolic plane is a universal covering of `P`.

*`a` is not a proper power in `pi_1(S)`.* For this paragraph move `P` so that its boundary curves are geodesics. (If two of them are homotopic in `S`, they become the same geodesic; as `P` is open, it is still embedded.) By (4b), `a` is not a proper power in `pi_1(P)`. It is not homotopic in `P` to a boundary curve either, because it is tight there and has a crossing. So the axis of `a` lies in a component `Q` of the preimage of `P`, and the elements of `pi_1(S)` that keep `Q` are those of `pi_1(P)`, up to conjugation. If `a` is a power of an element `b` of `pi_1(S)`, then `b` keeps this axis, hence `Q`, and so `b` lies in `pi_1(P)` and `a = b` or its inverse.

*The drawing is tight in `S`.* Now `P` is again the neighbourhood in which `a` is drawn. Two lifts of `a` to the plane that lie in different components of the preimage of `P` do not meet, so they are not linked. Two lifts in the same component cross at most once, by (4b) and section 0 for `P`, and no lift crosses itself. If two lifts cross exactly once, they are linked, because their four ends are different. So the condition of section 0 holds in `S`.

As in (4c), `a` comes apart in `d` sheets if and only if there is a homomorphism from `pi_1(S)` to the permutations of `d` sheets, transitive on the sheets, and a sheet `s` such that `x^j(s) != s` for `1 <= j <= n` and `y(x^n(s)) = s`. Here `x` and `y` also stand for their permutations, and products of permutations are read from left to right, like paths.

**Lower bound.** `x` has a cycle of length at least `n+1`, so `d >= n+1`. As `x` bounds a part of `S` without punctures, `x` is a product of commutators, so its permutation is even. If `d = n+1`, it is a cycle of length `n+1`, which is even only if `n` is even.

**Upper bound.** Let `d = n+1` for even `n` and `d = n+2` for odd `n`. So `d` is odd and at least 3. Let the sheets be the elements of `Z/d`, let `x` act as `j -> j+1`, and let `s = 0`. Then `x^j(0) != 0` for `1 <= j <= n`. Let `S_1` and `S_2` be the two parts of `S`, with `y` in `S_2`. The permutation `x` is even, so it is a commutator, and the homomorphism can be defined on `pi_1(S_1)`, with 1 for the remaining generators.

*If `y` does not separate `S_2`:* cut `S_2` along `y`. By the classification of surfaces `pi_1(S_2)` has free generators `y, g, g_3, g_4, ...` such that `x` or its inverse is `[y,g]^(±1) [g_3,g_4] ...`, for one choice of the sign. (If one finds `y^-1` in place of `y`, use `[y^-1, yg] = [y,g]^-1`.) The generators `g_3, g_4, ...` will act as 1. So we need that `[y,g]` acts as `x` or as `x^-1`, and we are told which of the two. Let `y` act as `j -> n-j`, an involution that carries `n` to `0`. Let `g` be a permutation such that `g y g^-1` is the involution `y x^(∓1)`, that is, the map `j -> n-j∓1`. Both are reflections of a polygon with an odd number `d` of corners and have one fixed point, so they are conjugate. Then `[y,g] = y (g y^-1 g^-1) = y y x^(∓1) = x^(∓1)`, and we choose the sign that is needed.

*If `y` separates `S_2`:* then `y` and `z` bound parts of positive genus without punctures. Let `y` act as an even permutation that carries `n` to `0`: a cycle of length 3, if `n != 0` in `Z/d`, which holds. The permutation of `z` is a product of those of `x` and `y`, up to inverses, so it is even. Even permutations are commutators, so the homomorphism extends over the parts that `y` and `z` bound. QED
