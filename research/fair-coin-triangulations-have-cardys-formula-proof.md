---
rg: 2
id: fair-coin-triangulations-have-cardys-formula-proof
kind: route
title: "Transport along cluster boundaries without rotation invariance, and a conserved quantity that fixes the linear map"
target: fair-coin-triangulations-have-cardys-formula
requires: []
---

*17 December 2026. AI proof, read in two rounds by two other AI agents, whose repairs are included. It depends on the OpenAI preprint "Cardy's formula for critical Poisson-Voronoi percolation" (23 September 2026), called [V] below; statements of [V] are quoted by their names. No human expert has read it.*

**Notation.** Spacing `eps`; `w = exp(2 pi i/3)`; `z_t` is the centre of the triangle `t`; labels `l = (L,C)` and tags as in the claim. If `C` contains a triangle, the union of its triangles has one simple one-coloured boundary circuit `P`, the *rim*, and `l` is determined by `P`; otherwise `C` is a single open edge with two tags. For a bounded function `f` put, with sums over the triangles tagged by `l`,

    U_l(f) = sum f(z_t) p_t w^j,   Q_l(f) = sum f(z_t) q_t w^(-j),   V_l(f) = U_l(f) + Q_l(f) = sum f(z_t) d_(t,j),
    V'_l(f) = sum f(z_t) conj(d_(t,j)),        U'_l(f) = sum f(z_t) conj(p_t) w^(-j).

`V` is the weighted sum of the steps along the rim, so `V_l(1) = 0` for every finite label. Norms and products of such families are `E sum_l`. The constants `C, c > 0` depend on `T` only.

## 1. What is taken over from [V]

[V] treats the Delaunay triangulation of random points with fair colours. Read for a fixed periodic triangulation, its arguments simplify, because the geometry is not random: every "good geometry" event holds for small `eps`, all moments of local geometric sums are bounded, and probabilities given the points are probabilities. Where [V] resamples points and colours outside kept data, only the colours are resampled. Lines used for cutting are chosen so that they contain no vertex and no edge; for countably many `eps` only countably many positions are excluded.

*Shifts.* In [V] local models are placed on the grid `h Z^2`. Here a placement is moved to the nearest vector of `eps` times the period lattice. So a pattern depends on `eps`, by a displacement of order `eps`. This is harmless: move plugs and connectors by a homeomorphism with displacement `O(eps)`; the crossing constants, the collars (of width `sqrt(h eps)`, much larger than `eps`), the masks and the bound for closed sums are uniform for all patterns near a nominal one.

The probabilistic input (Proposition "Established input") becomes:

- *One arm.* `P(one-coloured arm from r to R) <= C (r/R)^c`, by box crossing.
- *Five arms.* At most `C (r/R)^2`. For blocks of a fixed size `r_1` (depending on `T`) the usual count gives `C R^(-2) >= P(5 arms from r_1 to R) >= c R^(-2)`. For the upper bound colour the block in one colour, at constant cost, and contract it to one vertex; then the planar argument applies that at most one block in a square has five arms to prescribed separated parts of its boundary. It uses translations, box crossing and separation of arms. Then divide, by quasi-multiplicativity.
- *Four alternating arms.* At most `C (r/R)^(1+c)`. Let `g` be the indicator of a crossing of a square of side `R`, divided into blocks of side `r`, and let `B` run through the blocks in the middle third. Put `g_B = E[g | colours in B] - E g` and `G = sum_B g_B`. Follow the interface that starts at a corner and decides `g`, revealing every block it meets, and let `J` be what is revealed. A block in the middle is revealed only if there is an arm from it to distance `R/4`, so with probability at most `delta = C (r/R)^c`. Whether `B` is revealed is decided before its colours are seen, so `||E[G|J]||^2 = sum_B P(B revealed) ||g_B||^2 <= delta ||G||^2`. Since `g` is a function of `J`, `||G||^2 = E[G g] = E[E[G|J] g] <= sqrt(delta) ||G||`, hence `sum_B ||g_B||^2 <= delta`. Finally `||g_B|| >= c P(four arms from B to distance R)` for each of these blocks: given four well separated arms, `g` is decided by whether they are joined to a black or to a white cross in the middle of `B`, and with probability at least `c` the colours in `B` contain such a cross with ends from which the joining crossings near the boundary of `B` have conditional probability at least `c`, for each of the two colours. There are about `(R/r)^2` blocks.

The sections of [V] use from the law of the points only: translations, independence of separated regions, the inputs above, positive association, the BK and Reimer inequalities, and rotations. Rotations of the law are used for crossing bounds in all directions, which are assumed here, and in Section "The affine part and endpoint potentials": for the scalar in "Affine straight means" and for rotated copies of the reference plug in the standard representatives. Section 2 replaces the last two, and Sections 3 and 4 follow the change to the end.

The exact basis of all this is Proposition "Finite orthogonality": with `(Z_t)_l = w^j` if `l` tags `t` with `j`, and 0 otherwise, `E sum_l (Z_t)_l conj((Z_u)_l)` is 0 for `t != u` and `3/4` for `t = u`. Hence for bounded `f`, `g` and any coefficients `c_t`, `c'_t`

    E sum_l (sum f c_t w^j) conj(sum g c'_t w^j) = (3/4) sum_t f(z_t) conj(g(z_t)) c_t conj(c'_t).            (1)

## 2. The rule for straight transports

Fix `h` and one admitted reference type, as in [V]. In [V] a mean transport over a long straight connector is computed for one direction and then rotated. Here the reference plug is never rotated. For each direction `e^(i s)` attach to it an outgoing stub that turns into the direction `e^(i s)` and an incoming stub that arrives in that direction; both stay in a disc of radius `C h`. Let `h A_s(r)` be the mean of `i_e` (for `X = Q`) for the transport of length `r h` in the direction `s` between two copies, `r > D`.

*(a) Along a line.* Inserting a middle copy and using Lemma "Comparison by a common closure" gives `A_s(r + r') = A_s(r) + A_s(r')` in the limit, and `|A_s(r)| <= C` for `D+1 <= r <= D+4`, uniformly in `s`, since these are short templates from a compact family. As in [V] this forces `A_s(r) = m(s) r` with `|m(s)| <= C`. Another choice of the stubs, or of the reference type, does not change `m(s)`: insert near each end one copy of the old kind; the new transport is then the old one over a length `r - C`, plus two short pieces of bounded mean.

*Rounding.* The displacement between two placed copies is a vector of `eps` times the period lattice, and one nominal vector may be rounded in several ways. For nominally parallel displacements let `B(v)` be the mean for the exact displacement `v`, and let `j` be a bounded number of lattice steps. Additivity gives `B(v+j) + B(v') = B(v) + B(v'+j) + o(1)`, so `B(v+j) - B(v) = u + o(1)`, where `u` may depend on `eps`, `j` and the direction, but not on `v`. Then `B(v + nj) - B(v) = n u + o(1)` for every fixed `n`, and this is at most `C h` in modulus. So `u -> 0`.

*(b) Around a triangle.* Let `v_1 + v_2 + v_3 = 0` with `v_i = r_i e^(i s_i)`. Place reference copies at the corners of the triangle with sides `K v_i`, `K` a large integer, and join them by a closed simple system. Its three transports sum to `o(1)` in mean, by Proposition "The state cochain". At each corner the incoming stub of one direction and the outgoing stub of the next are chosen disjoint; compared with (a) this costs a bounded amount. So `K |sum r_i m(s_i)| <= C` for all `K`, thus `sum r_i m(s_i) = 0`. In the same way, going there and back gives `m(s + pi) = -m(s)`.

So `M(r e^(i s)) = r m(s)` is additive on the countable group of vectors that occur (enlarge it so that it is a vector space over the rationals and dense), and bounded on bounded sets. Hence it is real-linear: there are `a_h, b_h`, bounded in `h`, with

    M(v) = a_h v + b_h conj(v).

For `X = V` the proof of "Normalization of the tangent field" is pure geometry of the plane and works in each direction: `|M_V(v) - v| <= C` for arbitrarily long `v`, so `M_V(v) = v`.

*(c) The rest of the section.* The standard representatives of [V] consist of straight legs and short corner pieces. The corners now form a compact family indexed by the incoming and the outgoing direction, with unrotated plugs; a finite cover gives uniform constants as before. Proposition "Endpoint potentials" holds with `a_h (z_t - z_s)` replaced by `M(z_t - z_s)`.

In Section "Transport along actual arcs" the rule is used after summation by parts. For `V'`, the complex conjugate of `V` with `conj(f)`, the statements hold with `M(v) = conj(v)`. Subtract `a_h` times the identity for `V` and `b_h` times the identity for `V'` from the one for `Q`: the displacements cancel. All other steps are unchanged. Along a subsequence `a_h -> a`, `b_h -> b`, and the bulk transport theorem reads: *from every sequence `eps -> 0` one can choose a subsequence and numbers `a, b` such that in every bulk patch that contains `B(x,6R)`, and for all smooth `f` supported in `B(x,R)`,*

    max over rims P not inside B(x,4R) of |Q_P(f) - a V_P(f) - b V'_P(f)|  ->  0   in probability.            (2)

(A bulk patch is a region in which the triangulation is `eps T`; outside, it may be completed to any finite simple triangulated sphere with fair colours.)

*(d) With a rotation symmetry* of order `m >= 3`, put the origin at a centre of this symmetry, let it be multiplication by `g`, and choose the countable set of vectors so that `g` maps it to itself. The rotated reference plug is admitted as well, and `M` does not depend on the reference type, so `M(gv) = g M(v)`. This reads `b_h conj(g) = b_h g`, and `g^2 != 1`, so `b_h = 0` and `b = 0`.

## 3. The linear map is elliptic

Put `R = Q - aV - bV'`. Section "Nondegeneracy" of [V] shows `E sum_l R_l(f) conj(V_l(f)) -> 0`. Its proof replaces `V_l(f)` by the contour integral `Y_l = int_P f dz` (0 for single edges), with `||V(f) - Y|| -> 0`, shows that small rims carry little of `||Y||^2` and that the sum of `|Y_P|` over rims of diameter at least `b_0` has bounded moments, and then uses (2) and `||R(f)|| <= C`. All of this holds here; the same is true for `V'(f)` and `Y'_l = int_P f d conj(z)`.

*Plane waves.* Let `f = x(z) exp(i Re(conj(k) z))` with a fixed smooth `x` of compact support and `k = |k| e^(i s)`. The integral of `df` around a rim is 0. Since `d Re(conj(k)z) = (conj(k) dz + k d conj(z))/2`, this gives

    conj(k) Y_l + k Y'_l = 2i * int_P exp(i Re(conj(k)z)) dx,

and by (1) the right side has norm at most `C(x)`, independent of `k`, up to `o(1)`. With `y = conj(k)/k`, a number of modulus 1,

    || V'(f) + y V(f) || <= C(x)/|k| + o(1).                                              (3)

*Energy.* The real part of `(V - 2Q) conj(V) = (U-Q) conj(U+Q)` is `|U|^2 - |Q|^2`. By (1) and `|p_t|^2 - |q_t|^2 = (4/sqrt 3) area(t)`,

    E Re sum_l (V_l - 2Q_l)(f) conj(V_l(f)) = sqrt(3) sum_t area(t) |f(z_t)|^2 -> sqrt(3) I,   I = int |x|^2.

Insert `Q = aV + bV' + R` and (3), and put `X = a - b y`:

    (1 - 2 Re X) ||V(f)||^2 = sqrt(3) I + O(1/|k|) + o(1).                                  (4)

By (1), `||V(f)||^2 <= C I`. So `1 - 2 Re a + 2 Re(b y) >= c > 0` for every `y` of modulus 1, that is

    1 - 2 Re a > 2 |b|,      hence |1 - a| >= 1 - Re a > |b|.                                (5)

## 4. The limit of the observable

Section "The observable and the crossing limit" attaches to a marked domain a function `F_m` on dual edges with values in an equilateral triangle; its boundary values on the three arcs lie on the three sides, and one coefficient on one side is exactly the crossing probability. This part is exact for fair colours on any triangulated disc. Subsequential limits `F` are continuous by the one-arm bound. By orthogonality against the exterior triangle, `E[w_* U_(l_*)(f)] = 0` for test functions `f` inside the domain. Now `U = V - Q = (1-a) V - b V' - R`, and `E|R_(l_*)(f)| -> 0` by (2) and boundedness in `L^2`. As in [V], grouping the two triangles at each edge turns `E[w_* V_(l_*)(f)]` into `(1/4) int F df ^ dz` and in the same way `E[w_* V'_(l_*)(f)]` into `(1/4) int F df ^ d conj(z)`, up to `o(1)`. Therefore

    int F df ^ ((1-a) dz - b d conj(z)) = 0    for all smooth f with compact support,

which is the equation `(1-a) d_(conj z) F + b d_z F = 0` in the sense of distributions. Put `nu = b/(1-a)`, `|nu| < 1` by (5), and `u = A(z) = z - nu conj(z)`. This map preserves orientation, and the equation says that `F` is holomorphic in `u`. The boundary conditions do not mention the coordinate. By Lemma "Boundary uniqueness", applied in `A(D)`, `F` is the conformal map from `A(D)` to the triangle that respects the marks. This is Cardy's formula for `A(D)` along the subsequence, for polygonal domains, and Proposition "Fixed-buffer Jordan comparison" carries it to all Jordan domains. (In that comparison convex Voronoi cells are replaced by barycentric cells, which are star-shaped around their vertices; two cells that touch belong to a common triangle, so they are neighbours.)

It remains to show that `a` and `b` do not depend on the subsequence.

**With a rotation symmetry** of order at least 3 nothing remains: `b = 0` by Section 2(d), so `nu = 0`, `A` is the identity, and the limit is the same along every subsequence. The formula agrees: the rotation multiplies `p_t q_t` and `Q_l(1)^2` by `g^2`, so `sigma = 0`. Sections 5 to 7 are needed only without such a symmetry.

## 5. The energy near a square when the colours outside are frozen

Let `R_l(g) = sum g(z_t)(c_t w^(-j) + c'_t w^j)` over the tags of `l`, with coefficients `|c_t|, |c'_t| <= C eps`. With frozen colours the exact relation (1) is false in general: on the octahedron with two adjacent corners frozen in different colours, two neighbouring triangles can give `-w/16` instead of 0. A bound survives.

**Lemma 1.** *Let `D` be a finite set of vertices, connected and with connected complement. Freeze the colours outside `D` so that all walls are finite; let the colours in `D` be fair and independent. An* entry *is a triangle with exactly one corner in `D` whose other two corners have different colours. Let `n` be the number of entries. The walls outside `D` join the entries in pairs. Let `G*` be the graph of the dual edges that cross an edge with at least one end in `D`, with one more edge for each of these `n/2` pairs. Use labels `(L,C)` with `C` a component of `G*` minus `L`. Then for numbers `g(z_t)` that vanish unless `t` has all corners in `D`*

    E sum_l |R_l(g)|^2 <= C 2^(n/2) eps^2 sum_t |g(z_t)|^2.

*Proof.* `G*` is a planar graph with degrees at most 3. The proofs of "Two defects" and "Finite orthogonality" in [V] apply to a uniformly chosen even subgraph `X` of `G*` and to triangles `t` of degree 3 (vertices of degree 2 only subdivide edges). So for this ensemble (1) holds, with `3/4` replaced by a number at most 1. Colourings of `D` with the given frozen outside correspond one to one to the even `X` that contain all `n/2` additional edges: the colours can be recovered along paths, and they fit together because the outside is connected. The set of these `X` is a non-empty fibre of a linear map from the even subgraphs to `(Z/2)^(n/2)`, so it has probability at least `2^(-n/2)`. The sum on the left is not negative; condition on this event. []

**Lemma 2 (uniform energy).** *Let `S` be a square of side `s >= eps`, let `aS` be the concentric square of side `a s`, and `|g| <= 1`, `g = 0` outside `S`. For every colouring outside `2S` without infinite walls, `E[ sum_l |R_l(g)|^2 | colours outside 2S ] <= C s^2`, with the labels of the whole plane.*

*Proof.* Let `N(s)` be the supremum of the left side divided by `s^2` over positions, `g` and outside colourings; it is finite for each `s/eps`. Let `s >= C eps`.

*Exploration.* Call the vertices outside `2S` known. As long as there is a triangle with two known corners of different colours whose third corner is unknown and lies outside `(7/4)S`, reveal the third corner. At the end let `D` be the component of the unknown set that contains all vertices of `(7/4)S` at distance more than `C eps` from its boundary, and freeze the other unknown vertices, if any. (They have no common triangle with `D`, so they create no entries.) All rings below are trimmed by `C eps`. The colours in `D` are still fair and independent. Each revealed vertex has the colour of one of its two known neighbours, so it is joined in its own colour to the outside of `2S`; in particular the complement of `D` is connected. The third corner of an entry of `D` lies in `(7/4)S`. Follow the wall from an entry backwards. It cannot come back to `D` before it leaves `2S`: otherwise close it by a path in `D`; this curve separates the two known corners of the entry, and the one inside is joined in its own colour to the outside of `2S`, by a path that crosses neither the wall nor `D`. Cut each wall where it leaves `2S`. So the `n` entries are the ends of `n` disjoint pieces of walls that cross the ring `2S - (7/4)S`. Such pieces have black and white paths beside them, so `n >= 2i` gives `i` disjoint black crossings of the ring, and `P(n >= 2i) <= r^i` with `r < 1`, by box crossing and the BK inequality.

*Merging.* A component of `G*` minus `L` lies inside a component of the full dual graph minus `L`. Let `C_1, ..., C_k` be those that have tags in `S` and lie in the same component. If `k >= 2`, each of them reaches from `S` to the boundary of `D`. Follow it from a tag in `S` to the point where it meets a triangle with exactly one corner in `D`; up to there no additional edge is used. So in the ring `(7/4)S - (3/2)S` the components contain `k` disjoint dual crossings. Between two neighbouring ones there is the boundary of the triangles of one `C_i`. Each edge of this boundary has a triangle of `C_i` on one side and a triangle visited by `L` on the other, and is the side of the latter that `L` does not cross. So its ends have the same colour, and the boundary contains a one-coloured path across the ring. The `k` paths lie in disjoint sectors. Let `K` be the largest number of disjoint one-coloured paths across this ring, or 1 if there are none. Then `P(K >= 2i) <= 2 r^i`, and by Cauchy-Schwarz

    sum_l |R_l(g)|^2 <= K * (the same sum over the labels of G*).

*Recursion.* Choose `n_0, k_0` with `P(n > n_0 or K > k_0) <= 1/128`. On `n <= n_0, K <= k_0` Lemma 1, applied after the exploration, gives at most `C k_0 2^(n_0/2) s^2`. The other event is decided by the colours outside `(3/2)S`. Given all of these, divide `S` into 64 squares `S_i` of side `s/8`; then `2S_i` lies in `(3/2)S`, and `sum_l |R_l(g)|^2 <= 64 sum_i sum_l |R_l(g 1_(S_i))|^2` has conditional expectation at most `64 N(s/8) s^2`. So `N(s) <= C + N(s/8)/2`. Iterate down to `s` of order `eps`, where `N` is bounded. []

**Lemma 3 (two places).** *Let `S, S'` be squares of side `s` such that no triangle meets both `2S` and `2S'`, with `g, g'` as above. Then `E[ sum_l |R_l(g)|^2 * sum_l |R_l(g')|^2 ] <= C s^4`.*

*Proof.* Write `T, T'` for the two sums. For a colouring `e` of `2S` let `T'(e)` be the value of `T'` after the colours in `2S` have been replaced by `e`, and `T'_max = max_e T'(e)`. This does not depend on the colours in `2S`, so by Lemma 2 `E[T T'] <= E[ T'_max E[T | colours outside 2S] ] <= C s^2 E[T'_max]`. It remains to show `E[T'_max] <= C s^2` for every fixed colouring outside `2S` and `2S'`. Run the proof of Lemma 2 for `S'`. The exploration, the entries and `K` do not depend on `e`. Given the exploration, the labels of `G*` depend on `e` only through the way in which the walls outside join the `n` entries in pairs. (Changing finitely many colours creates no infinite wall.) This pairing is planar, so there are at most `2^n` cases; for each of them choose one `e` that realises it, depending on the colours outside `2S'` only. On `n <= n_0, K <= k_0` add the bounds of Lemma 1 for all cases: `T'_max` has expectation at most `2^(n_0) C k_0 2^(n_0/2) s^2`. On the other event divide `S'` into 64 squares, keep `S`, and use `max_e T' <= 64 sum_i max_e T'_i`. The recursion closes as before. []

## 6. No energy is lost

**Lemma 4.** *Along the subsequence, for `R = Q - aV - bV'`, every smooth `f` with compact support and every `b_0 > 0`: `E sum over rims P with diam(P) >= b_0 of |R_P(f)|^2 -> 0`.*

*Proof.* Take `s` much smaller than `b_0` and write `f = sum f_i`, `f_i` smooth, bounded by `max|f|`, supported in squares `S_i` of side `s`; there are `C s^(-2)` of them. Expand the square.

*Near pairs*, at distance less than `10 s`: there are `C s^(-2)`. If a rim of diameter at least `b_0` visits `S_i`, there is an arm from `2S_i` to distance `b_0/4`, an event outside `2S_i`. By Cauchy-Schwarz and Lemma 2 each pair contributes at most `C (s/b_0)^c s^2`. Together: `C (s/b_0)^c`.

*Far pairs*, finitely many for fixed `s`. Let `X = max |R_P(f_i)|` over the rims that leave the ball in (2) around `S_i`; the rims that visit both `S_i` and `S_j` are among them. Let `T_i, T_j` be the full sums as in Lemma 3. For `u > 0`

    sum_P |R_P(f_i)| |R_P(f_j)|  <=  u * sum_P |R_P(f_j)|  +  1(X > u) (T_i T_j)^(1/2).

Let `m` be the number of rims that visit `S_j` and leave `2S_j`. A wall follows each of its rims, so it crosses the ring too, and for one wall the components behind these rims are disjoint and cross the ring, so by "Merging" there are at most `K` of them. Hence `m` is at most `K` times the number of walls crossing the ring `(7/4)S_j - (3/2)S_j`. Both have exponential tails, so `E m <= C` by Cauchy-Schwarz. As `sum_P |R_P(f_j)| <= m^(1/2) T_j^(1/2)`, the term with `u` has expectation at most `C u`. The other one has expectation at most `P(X > u)^(1/2) (C s^4)^(1/2)`, by Lemma 3, and tends to 0 by (2). Let `eps -> 0`, then `u -> 0`: the far pairs vanish. Now let `s -> 0`. []

## 7. The conserved quantity

By (1), exactly,

    E sum_l Q_l(f) conj(U'_l(f)) = (3/4) sum_t |f(z_t)|^2 p_t q_t.                              (6)

The left side has contributions from all scales. Compute it for the plane waves of Section 3.

*Small labels.* For a finite label `V_l(1) = 0`, so `U'_l(1) = conj(U_l(1)) = -conj(Q_l(1))` and `Q_l(1) conj(U'_l(1)) = -Q_l(1)^2`. The sum `E sum |Q_l(1)|^2` over the labels centred in a cell is finite (proof of "Closed-sum tail" in [V]). For labels of diameter less than `b_0` replace `f` by its value at the centre of the label, in two steps: compare with the value at the centre of a square of side `b_0` that contains the centre of the label, where the coefficients of the error are `O(b_0)` and (1) applies; then change this value, which costs `O(b_0^2) sum |Q_l(1)|^2`. The error has squared norm at most `C(f) b_0^2`. Hence, after `eps -> 0` and then `b_0 -> 0`, the labels of diameter less than `b_0` contribute `- I * J`, where `J |cell| = E sum_(l centred in a cell) Q_l(1)^2` at spacing 1.

*Large labels.* By Lemma 4 for `f` and for `conj(f)`, `Q_P(f)` may be replaced by `(aV + bV')_P(f)` in the norm of all rims of diameter at least `b_0`, and, taking conjugates, `U'_P(f) = V'_P(f) - conj(Q_P(conj f))` by `((1 - conj(a)) V' - conj(b) V)_P(f)`. Then `V, V'` may be replaced by `Y, Y'`, for which rims smaller than `b_0` carry little. By (3), `V' = -yV` up to an error of norm `C/|k|`. So with `X = a - b y`

    Q  becomes  X V,        conj(U')  becomes  -(conj(y)(1-a) + b) conj(V)  =  -conj(y) (1-X) conj(V),

and by (4) the large labels contribute

    -conj(y) X (1-X) ||V(f)||^2  =  -conj(y) X (1-X) sqrt(3) I / (1 - 2 Re X)   up to C/|k|.

*Comparison.* The right side of (6) tends to `I (3/4)(sum_cell p_t q_t)/|cell|`. The limits are taken in the order `eps -> 0`, `b_0 -> 0`, `|k| -> infinity`. With `sigma` as in the claim,

    sigma (1 - X - conj(X)) = - conj(y) X (1 - X),    X = a - b y,    for all y with |y| = 1.          (7)

Multiply by `y` and compare the coefficients of `y^2`, `y`, `1`:

    sigma b = b^2,      sigma (1 - 2 Re a) = b (1 - 2a),      sigma conj(b) = - a (1 - a).

If `b != 0`, then `b = sigma`, so `a` is real and `a^2 - a - |sigma|^2 = 0`; by (5) `a = (1 - sqrt(1 + 4|sigma|^2))/2`. If `b = 0`, then `sigma = 0` by the second equation and (5), and `a (1-a) = 0`, so `a = 0` by (5). In all cases

    b = sigma,     a = (1 - sqrt(1 + 4 |sigma|^2))/2,     nu = b/(1-a) = 2 sigma/(1 + sqrt(1 + 4|sigma|^2)).

These numbers do not depend on the subsequence, so the crossing probabilities converge along the whole sequence. This proves the claim. []

**Remarks.** (i) (5) and the result agree: `1 - 2a = sqrt(1 + 4|sigma|^2) > 2|sigma| = 2|b|` always. (ii) (4) gives the energy of plane waves in the limit; it agrees with that of a CLE(6) stretched by `A`, computed from its scale and rotation invariance. (iii) Moving vertices inside the cell changes both sums in `sigma`, but not `sigma`: if the drawing changes by a periodic displacement, then `V` changes by a sum that vanishes on large scales, and (6), polarised, shows that the two changes cancel. (iv) With a symmetry of order at least 3, `a = b = 0`: on large scales the irregular part `Q` of the triangles averages out along every cluster boundary.
