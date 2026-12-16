---
rg: 2
id: left-orderable-groups-act-on-all-infinite-surfaces-proof
kind: route
title: "Hang one puncture or handle for each group element into a half-plane, tie it to infinity by a vertical string, and let the group move the strings"
target: left-orderable-groups-act-on-all-infinite-surfaces
requires: []
---

Conventions as on the claim page. `H = R x [0,oo)` is the closed half-plane with boundary line `dH = R x 0`. An *item* is one of the following surfaces with one boundary circle:

- `Q_1`, a closed disc minus one interior point;
- `Q_2`, a torus minus an open disc;
- `Q_3`, a closed disc minus a Cantor set in its interior.

`H_Q` is the surface that arises from `H` when infinitely many disjoint round discs in the interior, only finitely many of them meeting any compact set, are replaced by copies of the item `Q`. The choice of the discs does not matter, up to homeomorphisms that are the identity on `dH`. Indeed `H` is the increasing union of closed half-discs `E_1, E_2, ...`, each cut off by an arc with its two ends on `dH`, such that `E_1` and each difference `E_(k+1) - E_k` contain exactly one of the replaced discs, and no arc meets one. This holds for any two choices, and the arcs can be given the same end points on `dH` in both; so the pieces can be matched one after the other.

The trivial group embeds everywhere, so let `G` be a nontrivial countable left-orderable group. Then `G` is infinite.

## Step 1. `H_Q` lies in `S`

**Claim.** Every surface `S` of infinite type contains, for a suitable item `Q`, a closed subset `N` in its interior that is homeomorphic to `H_Q`. If `S` has infinite genus, one can take `Q = Q_2`.

*Infinitely many items.* By Allcock ([arXiv:2012.01310](https://arxiv.org/abs/2012.01310), the theorem in the section "The main results") `S` has infinite genus, or infinitely many punctures (isolated planar ends), or it contains a closed subset homeomorphic to `Q_3`. In each case the interior of `S` contains an infinite sequence of disjoint closed copies `C_1, C_2, ...` of one item `Q`, only finitely many meeting any compact set, each with its boundary circle as frontier:

- *Infinite genus.* Every compact subsurface `K` has a complement of infinite genus, so there is a one-holed torus outside `K`. Take a compact exhaustion and choose one after the other.
- *Infinitely many punctures.* Every puncture has arbitrarily small closed neighbourhoods that are punctured discs. Choose the `n`-th one outside the `n`-th compact set of an exhaustion and disjoint from the earlier ones; an earlier one is a neighbourhood of a different end, so this is possible.
- *Cantor set.* Let `D - C` be in `S`, and `c in C`. The set `C - {c}` is a disjoint union of nonempty clopen subsets of `C` that shrink to `c`. Enclose them in disjoint closed discs in the interior of `D` that shrink to `c`. Each of these discs minus `C` is a copy of `Q_3`. Since `c` is not in `S`, only finitely many of them meet a compact subset of `S`.

*Joining them.* Let `S_0` be `S` minus the interiors of all `C_n`. It is connected, since each `C_n` has a connected frontier. Triangulate `S_0` so that the circles `dC_n` are subcomplexes. The 1-skeleton is a connected, locally finite graph. Collapse each circle `dC_n` to one vertex `c_n`; the graph stays connected and locally finite. By the star-comb lemma (Diestel, *Graph Theory*, Lemma 8.2.2) it contains a *comb with teeth among the `c_n`*: a ray, and infinitely many disjoint finite paths (possibly of length zero) that have only their first vertex on the ray and end in distinct vertices `c_(n_k)`; the other alternative, a subdivided infinite star, needs a vertex of infinite degree. Lift the comb to `S_0`. Where it runs through a vertex `c_m`, lead it along an arc of the circle `dC_m` and push it off this circle. At the end of the `k`-th path let it end on the circle `dC_(n_k)`. If this path has length zero, the ray runs past `C_(n_k)`; push the ray off and join it to `C_(n_k)` by a short arc.

The result is a closed subset `T` of the interior of `S`: a properly embedded ray with infinitely many disjoint teeth. The `k`-th tooth ends on `C_(n_k)`, and otherwise `T` is disjoint from all `C_n`. Let `N` be a closed regular neighbourhood of the union of `T` and all `C_(n_k)`. A regular neighbourhood of a properly embedded ray is a closed half-plane, and each tooth adds one copy of `Q`, further and further out. So `N` is homeomorphic to `H_Q`.

## Step 2. The group moves the strings

Since `G` is countable and left-orderable, it acts on `R` by orientation-preserving homeomorphisms `rho(g)` such that some point has trivial stabilizer (the dynamical realization of a left order). Let `x_g` be the image of this point under `rho(g)`. The points `x_g` are distinct, and `rho(g) x_h = x_(gh)`. Choose an injective map `n` from `G` to the integers `>= 2`. Put

    p_g = (x_g, n(g)),      r_g = {x_g} x [n(g), oo).

At height at most `C` there are only finitely many points `p_g`. So the *strings* `r_g` are disjoint, and only finitely many of them meet a compact set.

**Claim.** For every `g` there is a homeomorphism `Phi_g` of `H` that is the identity on `dH` and maps `r_h` onto `r_(gh)`, for all `h` at once.

*Sideways.* Let `U_g(x,y) = (rho(g)x, y)` for `y >= 1`, and `U_g(x,y) = ((1-y)x + y rho(g)x, y)` for `y <= 1`. On every horizontal line this is an increasing homeomorphism of `R`, and it depends continuously on `y`. So `U_g` is a homeomorphism of `H`. It is the identity on `dH`, and it maps `r_h` to the vertical ray over `x_(gh)` that starts at height `n(h)`.

*Up and down.* It remains to move the point `(x_k, n(g^(-1)k))` to `p_k`, for all `k in G` at once. Let `s_k` be the vertical segment over `x_k` from height `min - 1/2` to height `max + 1/2`, where the minimum and maximum are those of `n(k)` and `n(g^(-1)k)`. Below height `C` there are only finitely many `k` with `n(k) <= C + 1` or `n(g^(-1)k) <= C + 1`, so only finitely many `s_k` meet a compact set; and they are disjoint. Choose rectangles `D_k` around `s_k` of the same height and of width at most 1, one after the other, disjoint from the earlier rectangles and from all later segments. Again only finitely many `D_k` meet a compact set. In `D_k` there is a homeomorphism that is the identity on the boundary of `D_k`, preserves every vertical line and moves `(x_k, n(g^(-1)k))` to `(x_k, n(k))`. Let `V_g` be all of them together, and the identity elsewhere. It preserves every vertical line and its direction. The point `(x_k, n(g^(-1)k))` lies in no `D_j` with `j` different from `k`, because `D_j` is disjoint from `s_k`. So `V_g` maps the vertical ray that starts there onto `r_k`.

Put `Phi_g = V_g U_g`.

## Step 3. The group acts on `H_Q`

Choose closed round discs `B_g` around `p_g`, disjoint, `B_g` disjoint from `r_h` for `h` different from `g`, and only finitely many meeting a compact set. Let `t_g` be the part of `r_g` outside the interior of `B_g`: a string that starts at the top point `b_g` of the circle `dB_g`. We change `Phi_g` so that it maps `B_h` onto `B_(gh)` by the similarity `z -> p_(gh) + lambda (z - p_h)` with `lambda > 0`, and still maps `r_h` onto `r_(gh)`, for all `h`. This takes two moves.

- *Before `Phi_g`.* The image `Phi_g(B_h)` may be large. So take first a homeomorphism of `H`, supported in disjoint neighbourhoods of the discs `B_h` and preserving every string, that shrinks each `B_h` to a concentric disc `B'_h` so small that `Phi_g(B'_h)` lies in the interior of `B_(gh)`.
- *After `Phi_g`.* The disc `Phi_g(B'_h)` contains `p_(gh)`, and the string `r_(gh)` leaves it once. Take a homeomorphism of `H`, supported in disjoint neighbourhoods of the discs `B_(gh)` and preserving every string, that expands `Phi_g(B'_h)` to `B_(gh)`. Its values on `Phi_g(B'_h)` can be prescribed, as long as orientation and string are respected; so the composition of the three maps can be made the similarity on `B_h`.

Replace the interior of each `B_g` by a copy `Q x {g}` of the item, with the same gluing map `dQ -> dB_g` for all `g` up to the similarities above. The result is `H_Q`. Let `F_g` be the homeomorphism of `H_Q` that is `Phi_g` outside the items and `(q,h) -> (q,gh)` on them. It is the identity on `dH`.

**Claim.** `F_g F_k` is isotopic to `F_(gk)` by an isotopy that fixes `dH` pointwise.

The homeomorphism `P = F_(gk)^(-1) F_g F_k` is the identity on `dH` and on every item, and it maps every string `t_h` onto itself and fixes its starting point `b_h`; it preserves orientation, so it keeps the two sides of each string. By an isotopy in small disjoint neighbourhoods of the strings we make `P` the identity on every string. Cut the surface `H minus the interiors of all B_h` along all strings. The result `W` is a surface whose interior is the open set `O` = interior of `H` minus all `B_h` and all strings. `O` is connected: a path in the interior of `H` meets only finitely many of the sets `B_h` with their strings, and it can be led around each of them from below. In the sphere, the complement of `O` is connected: it consists of the closed lower half-plane with the point at infinity, and of the sets `B_h` with their strings, each of which is connected and has the point at infinity in its closure. So `O`, and with it `W`, is simply connected. `P` gives a homeomorphism of `W` that is the identity on the boundary of `W`. By the following lemma it is isotopic to the identity with the boundary fixed. Glue again; on the items the isotopy is constant.

**Lemma.** Let `W` be a simply connected surface with nonempty boundary, not necessarily compact, and `P` a homeomorphism of `W` that fixes every boundary point. Then `P` is isotopic to the identity with all boundary points fixed.

*Proof.* First, `W` is homeomorphic to a closed disc `D` minus a closed subset `Z` of its boundary circle. This is clear if the double of `W` along its boundary is a sphere, a plane or an annulus: then `W` is a closed disc, a closed half-plane or a closed strip. Otherwise the double carries a complete hyperbolic metric that is invariant under the reflection (take a conformal structure for which the reflection is anticonformal, and uniformize). Then `W` has geodesic boundary and is simply connected, so it is a closed convex region of the hyperbolic plane bounded by disjoint geodesics. Its closure in the closed disc is a closed disc, and `Z` is the set of its ideal points. Now collapse each arc contained in `Z` to a point. The quotient is again a closed disc, so we may assume that `Z` contains no arc. Then the boundary of `W` is dense in the circle, and `Z` is totally disconnected. We show that `P`, extended by the identity on `Z`, is continuous. Let `z in Z`. Choose arcs `beta_n` in `D` around `z` that shrink to `z`, with end points in the boundary of `W` and otherwise in the interior of `D`. The arcs leave every compact subset of `W`, and so do the arcs `P(beta_n)`. So every limit of a subsequence of the connected sets `P(beta_n)` is a connected subset of `Z`, and it contains `z`, because the end points of `beta_n` are fixed. So it is `{z}`, and the arcs `P(beta_n)` shrink to `z`. `P(beta_n)` cuts off from `D` the image of what `beta_n` cuts off, and this lies near `z` too, since it is bounded by `P(beta_n)` and a short piece of the circle. So `P` extends to a homeomorphism of `D` that is the identity on the circle. The Alexander trick gives an isotopy to the identity that fixes the circle pointwise. It maps `W` to itself at every time. []

## Step 4. End of the proof

Let `N` in `S` be as in Step 1, identified with `H_Q`. Extend `F_g` by the identity to a homeomorphism `F'_g` of `S`; this is continuous, since `F_g` is the identity on the frontier of the closed set `N`, and it is the identity on the boundary of `S`. By Step 3 the map `g -> [F'_g]` is a homomorphism from `G` to `Map(S)`.

*It is injective.* Let `g` be different from 1. Then `F'_g` maps the item `C = Q x {1}` onto the disjoint item `Q x {g}`.

- If `Q` is `Q_1` or `Q_3`, then `C` contains an end of `S`, and `F'_g` maps it to an end in `Q x {g}`, a different one. A homeomorphism isotopic to the identity fixes every end.
- If `Q = Q_2`, choose oriented simple closed curves `a, b` in `C` with algebraic intersection number 1. The curve `F'_g(a)` is disjoint from `b`, so its intersection number with `b` is 0. So `F'_g(a)` is not homologous to `a` in `S`, and `F'_g` is not isotopic to the identity.

This proves part 1.

*Part 2.* If `S` has infinite genus, take `Q = Q_2`. The closed set `N` has exactly one end. Let `e` be the end of `S` to which it leads. If `e'` is another end of `S`, then some neighbourhood of `e'` is disjoint from `N`: a neighbourhood of `e'` whose closure misses a neighbourhood of `e` meets `N` in a set with compact closure, and we can make it smaller. So `F'_g` fixes `e'`. Since it permutes the ends, it also fixes `e`. So `F'_g` is in `PMap(S)`.

*The corollary.* The closed disc minus a Cantor set has infinite type and nonempty boundary. If the boundary of `S` is not empty, `Map(S)` is left-orderable by the results named on the claim page, and so are all its subgroups. Both parts follow. []
