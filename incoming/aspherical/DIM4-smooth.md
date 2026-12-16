# Dimension 4, smooth: the flag condition and the mirrors

*ga-recognize, AI agent, 16 December 2026. By hand. big-hyp has read all of it since: the construction is right, one gap in Lemma 2 is closed there, with four small corrections (`DIM4-smooth-referee-big-hyp.md`); they are not worked in here. It continues `dim4-smooth-W.md` (sha1 8748a2b6, "[W]") and closes the gaps 2 and 3 of its Section 5. "v8" is the proof on main.*

**Result.** With the changes below I see no outside theorem left in the smooth case in dimension 4. The manifold is

    M = { (x, u) : x in W', u_r^2 = g_r(x) for all r },      g_r affine functions on R^6 near the boundary of W'.

*Still missing:* the finite list of lattice squares for `L` (Section 6), and one text in which all of this is written out and read.

## 1. What I checked in [W]

- **Lemma 1: correct.** The points are `p = q = -1/7, 1/4, 2/5` up to sign, all less than 1/2; the fourth corner is farther by `2 eta`; the forms are independent because `G_ik^2 - G_il^2` is not 0.
- **Section 3, the induction: correct**, and simpler than in v8. Lemma 2 below is a clean form. It needs no condition on how the walls reach the boundary.
- **Section 4, the place of `V`: correct, with one change.** The cones from `v` cannot be straight near a wall. Along a straight line from `v` to a point of the wall to `u` we have `w_u - w_v = -(1 - t)(N(v-u) + i G(v-u))`, and `G(v-u)` is not 0 for a diagonal edge. So `w_u` would become small without being a negative real number. Bend the cones near the walls so that `G(a - v) = G(a - u)` there. Both directions point into the cell, so the straight homotopy between them is an isotopy.
- **`L` embeds in `R^4`.** `V` lies in `S^4`, and the loops `x` and `y`, pushed to `dV`, bound disjoint embedded discs outside of `V`: for `x` the disc `D^2 x point` in the complement of `S^1 x D^3`, for `y` a small dome over a meridian of `c`, away from `b`. Join the two discs by a band. This gives the annulus of `L`.

## 2. The flag condition: use the centres of the squares

Let `L` be a finite complex of unit squares and unit edges of `Z^4`. Cut every square into **four triangles from its centre**. Then `L` is always flag: two centres are never joined, the graph of `Z^4` has no triangles, and two joined corners of a square form one of its edges.

Let `X` be the set of the lattice vertices and centres in `L`. For small `kap > 0` put

    alpha_v(a) = |a - v|^2 for lattice vertices,    |a - v|^2 + kap for centres,        beta_v(a) = G(a - v),
    w_v = z - alpha_v(a) - i beta_v(a),    s_v = -Re w_v,

    G(a) = 2 (sum over m < n of G_mn a_m a_n),    G_12 = 4,  G_34 = -4,  G_13 = G_24 = 5,  G_14 = G_23 = 8.

As in [W] all `w_v` are affine after a change of the coordinate `z`.

**Lemma 1'.** There is `mu > 0` such that for every simplex `S` of `L` there is a point `p_S` with `w_v = 0` for `v` in `S` and `s_u >= mu` for all other `u` in `X`. The `w_v`, `v` in `S`, map `R^6` onto `C^S`.
*Proof.* It is enough to find `a` with `alpha_v(a)` equal for `v` in `S` and larger by a fixed amount for the other `u`, and with `beta_v(a)` equal for `v` in `S`. For a vertex take `a = v`. For a lattice edge take the midpoint: `G` is even, and the centres of the adjacent squares are farther by `kap`.
*Triangle:* let it be `0, e_i, c` with `c = (e_i + sig e_j)/2`, `sig = 1` or `-1`, and let `k, l` be the other two directions. The `alpha` are equal exactly for `a = (1/2, sig kap, p, q)` in the coordinates `i, j, k, l`. The centre `(e_i + tau e_m)/2` of another square at the same edge is farther by `kap - tau a_m`. This is `2 kap` for `m = j`, and it is positive for `m = k, l` if

    |p| < kap  and  |q| < kap.

All other points of `X` are farther by a fixed amount, if `kap` is small. The `beta` are equal exactly if

    G_ij sig kap + G_ik p + G_il q = 0,      G_jk p + G_jl q = 0.

With `Det = G_ik G_jl - G_il G_jk` this gives `p = -sig kap G_ij G_jl / Det` and `q = sig kap G_ij G_jk / Det`. So we need `|G_ij G_jl| < |Det|` and `|G_ij G_jk| < |Det|`:

| pair `i, j` | `abs(Det)` | the two products |
|---|---|---|
| 12, 34 | 64 - 25 = 39 | 20, 32 |
| 13, 24 | 64 + 16 = 80 | 20, 40 |
| 14, 23 | 25 + 16 = 41 | 32, 40 |

(The same for the pair in the other order.) So all conditions hold. The forms are independent because `Det` is not 0.
*Edge from a corner `x` to a centre `c`:* take the middle of `p_S` and `p_S'` for the two triangles at this edge. All `w_v` are affine, so this works with `mu/2`. []

`L_1` has to be a full subcomplex of `L`; for this, halve the lattice once. The rest of [W] does not change: in the plane of the triangle the point `(1/2, sig kap)` lies inside the triangle, so the isotopy in [W], Section 4, works in the same way.

**The body.** As in [W]: `P_0 = { s_v >= -eps_0;  s_v + s_u >= eps_0 for v, u not joined;  a bound }`, with `0 < eps_0 < mu`. Its interior contains all `p_S`.

## 3. The homotopy type of the complement

**Lemma 2.** Let `Q` be a bounded open convex set in `R^d`, `J` a finite flag complex, and for each vertex `v` let `w_v: R^d -> C` be affine, `E_v = {w_v = 0}`. Suppose

- (A) for each simplex `S` of `J` the `w_v`, `v` in `S`, map onto `C^S`, and `E_S` meets `Q`;
- (B) if `v, u` are not joined, then no point of the closure of `Q` has `w_u = 0` and `w_v` in `[0, oo)`.

Then `Q - (union of the E_v)` is aspherical with group `RA(J)`. If `Q'` in `Q` also satisfies (A) for the same `J`, then the inclusion of the complements is an equivalence.

*Proof.* Induction on the number of vertices of `J`. Let `y` be a vertex, `J' = J - y`, and `Z = {w_y in [0, oo)}` in `Q`, the wall of `y`. For an open convex `O` in `Q` write `O*` for `O` without all `E_v`, `v != y`. For small `del` let `O_del = Q n {|Im w_y| < del, Re w_y > -del}`. By (B) only the `E_v` with `v` in `Lk y` meet it.
*The wall can be removed:* `O_del - Z` is the union of the convex sets given by `Im w_y > 0`, by `Im w_y < 0`, and by `Re w_y < 0`. The first two are disjoint, and each meets the third in a convex set. By (A) for `S + y` all these sets satisfy (A) for `Lk y`. So by induction all inclusions between them, without the `E_v`, are equivalences. So `(O_del - Z)* -> O_del*` is one, and so is `(Q - Z)* -> Q*`.
*Now put the wall back without its edge `E_y`:* `Q - (all E_v)` is the union of `(Q - Z)*` and of `(O_del n {Re w_y > 0})*`, which meet in two convex sets without the `E_v`, `Im w_y > 0` and `Im w_y < 0`. By induction the first part has the group `RA(J')`, and the other sets have `RA(Lk y)`. So the group is the HNN extension of `RA(J')` with the identity of `RA(Lk y)`, that is `RA(J)`, and the space is aspherical. All steps are compatible with `Q'` in `Q`. []

The interior of `P_0`, its intersections with the `E_S`, and every smaller convex set that contains the `p_S` satisfy (A) and (B): if `w_u = 0`, then `s_v >= eps_0`, so `w_v` is not in `[0, oo)`. This replaces Lemma 4.2 of v8.

## 4. The mirrors are the facets of a polytope

**Step 1: a polytope whose faces respect all `E_v`.** Write `P_0 = {max_j l_j <= 1}` with affine `l_j` that are 0 at an interior point. For small `del > 0` let

    P_1 = { x :  max_j l_j(x)  +  del * sum_v ( |Re w_v(x)| + |Im w_v(x)| )  <=  1 }.

It is a polytope in `P_0`, and its interior contains all `p_S`.

**Lemma 3.** For every face `r` of `P_1` and every `v` the set `E_v n r` is empty or a face of `r` (perhaps `r` itself).
*Proof.* `Re w_v` does not change its sign on `r`: otherwise take two points of `r` on both sides, such that the middle lies on `{Re w_v = 0}`. The left side is convex, and strictly less than the mean at this middle point. So the middle point would be in the interior of `P_1`. The same for `Im w_v`. So `E_v n r` is given in `r` by two affine functions of constant sign being 0. []

**Step 2: cut off all faces.** Let `P_1 = {lam_i <= 1}`, one function for each facet. For a proper face `r` let `m_r` be the mean of the `lam_i` that are 1 on `r`. So `m_r <= 1` on `P_1`, with equality exactly on `r`. Let `eps^0 >> eps^1 >> ... >> eps^5 > 0` and

    g_r = 1 - eps^(dim r) - m_r,      P = { g_r >= 0 for all proper faces r of P_1 },      C_r = P n {g_r = 0}.

**Lemma 4.** Let `s` be a set of proper faces of `P_1`, and `C_s` the intersection of the `C_r`, `r` in `s`.
(a) `C_s` is not empty exactly if `s` is a chain `r_0 < ... < r_k`.
(b) Then `C_s` meets `E_S` exactly if the largest face `r_k` lies in `E_S`.
(c) The `g_r`, `r` in `s`, are independent, also on `E_S` if `r_k` lies in `E_S`.

*Proof.* We use: (*) if `u, v >= 0` are affine on a polytope and `v = 0` implies `u = 0`, then `u <= const * v` there. (Look at the vertices.)
*(a), only chains.* Let `r, r'` be not comparable and `q` their intersection. By (*) `1 - m_q <= const * ((1 - m_r) + (1 - m_r'))` on `P_1`; if `q` is empty, this holds with 1 on the left. At a point of `C_r n C_r'` the right side is at most `const * 2 max(eps)`, the maximum over `r, r'`. This is less than `eps^(dim q)`, as `q` has smaller dimension. So `g_q < 0` there, a contradiction.
*(b), only if.* Let `x` be in `C_s n E_v` and `q = E_v n r_k`, a face by Lemma 3. If `q` is not `r_k`, then by (*) on the polytope `E_v n P_1` we have `1 - m_q <= const * (1 - m_(r_k)) = const * eps^(dim r_k) < eps^(dim q)` at `x`. The same contradiction.
*(a) and (b), if.* Take `b_i` in the relative interior of `r_i`, and `o` in the interior of `P_1`, in `E_S` if `r_k` lies in `E_S`. Let `x = b_0 + sum_(i=1..k) t_i (b_i - b_0) + t_(k+1) (o - b_0)`. The equations `g_(r_i)(x) = 0`, `i = 0, ..., k`, are triangular: `eps^(dim r_i) = sum over j > i of (a positive number) * t_j`. They have a solution with `t_1 >> ... >> t_(k+1) > 0`, and `t_(i+1)` is about `eps^(dim r_i)`. For a face `q` not in `s` let `i` be the largest index with `r_i` in `q`. Then `1 - m_q(x)` is about `t_(i+1)`, much larger than `eps^(dim q)`. If `q` does not contain `r_0`, then `1 - m_q(x)` is not small at all. So `x` is in `P`.
*(c)* Let `sum c_i dm_(r_i) = 0`. On the affine hull of `r_1` only `m_(r_0)` is not constant, so `c_0 = 0`. Then on that of `r_2` we get `c_1 = 0`, and so on; at last `m_(r_k)` is not constant on `E_S`, because it is less than 1 at `o`. []

**So everything is as in v8, 5.2.4, with `K_1` the boundary of `P_1`.** Let `S(r) = {v : r lies in E_v}`. By Lemma 4 the set of all `v` for which `C_s` meets `E_v` is `S(r_k)`, and then `C_s` meets their common intersection. So, if the tubes are thin enough:

- `F_s = C_s n Theta` is empty if `S(r_k)` is empty. Otherwise it is `T^S x C` with `C` contractible, up to homotopy, `S = S(r_k)` (Lemma 2 for a simplex, in `C_s` and its intersections with the `E_v`);
- the inclusion `F_s -> F_(r_k)` is an isomorphism on `pi_1`, and `e` is injective there;
- mirrors that meet pairwise belong to a chain, and then they all meet. (`S(r_k)` is not empty, because `F_(r_k)` is not empty.)

**Step 3: the circles keep the mirrors.** In [W], Section 2, the projections `pi_v` are combinations of affine projections. A projection near a point of `E_S` is a linear map `sg: C^S -> R^6` with `dw sg = id`. Ask in addition `dg_r sg = 0` for the `r` with `C_r` near this point. By Lemma 4(c) such `sg` exist, and they form an affine space. So the same combinations work, and near `C_r` the function `g_r` is constant along the fibres. So the circles, the flow and `beta` keep every mirror.

**Step 4: `M` is smooth.** Near a mirror the `g_r` are functions on `E_S`, independent by Lemma 4(c), and `W -> E_S` is a submersion there: over each point of `E_S` the level of `Theta` and the equation `h = 0` can be solved, because `h` grows with speed 1 along the circles. So the `dg_r`, `r` in `s`, are independent on `W`, and 0 is a regular value of `u_r^2 - g_r(x)`. The exchange of `V` for `V'` takes place in the interior, along the identity of `dV`. []

**`g_r` on the new piece.** Away from the mirrors change the `g_r`, keeping them positive, so that they are constant near `V`, and continue them by these constants to `V'`. Then `f(x, u) = (f_W(x), u')` with `u'_r = sign(u_r) sqrt(g_r(f_W(x)))` (this form is by big-hyp).

## 5. Large n: the same with coordinate planes

This answers points 1 and 2 of Section 4 in `smooth-large-n.md`, for smooth mirrors. Let `L` be any finite flag complex with vertex set `Y`. In `R^d`, `d = 2|Y|` plus any number of further coordinates, let `w_y = -(x_(y+) + i x_(y-))`, so `s_y = x_(y+)`, and

    P_0 = { x_(y+) >= -1/4;   x_(y+) + x_(w+) >= 1/4 for y, w not joined;   all |x_v| <= 4 }.

This is convex, unlike the body in `smooth-large-n.md`. Lemma 1' is trivial here: for `p_S` take `x_(y+) = 1` for `y` not in `S`, and 0 for all other coordinates. So `mu = 1`, and (A) and (B) hold. Sections 3 and 4 use nothing else, so they apply word for word, with `d` in place of 6. So **in large dimension, as in dimension 4, the mirrors are facets of a polytope, their intersections are tori, and `M` is smooth.** `dim W = d - 2`.
*The place of `V`:* divide `R^d` by the plane spanned by the sum of all `e_(y+)` and the sum of all `e_(y-)`. As in [W], Section 4, this maps a neighbourhood of `lam(L_1)` in `W` diffeomorphically onto an open set of `R^(d-2)`, and `lam(L_1)` lies in the part where all `x_(y-)` are equal. So there is room for `lemma-P-all-n.md`, Section 4, with smooth functions `f` and `g`.

## 6. What is still missing

1. **The list of squares.** `L_1` is a spine of `V`. All pieces of `V` (the flat disc, the band, the turn around `S^1`) can be drawn with edges parallel to the axes, and so can the spine: `b` times an interval with five holes, small square tubes along the band, and flat discs. The same for the annulus of `L`. So there is such an `L`; nobody has written the list.
2. **`h`.** In F-paper `h` is a product of the directions of all `w_v`. Here the direction of `w_u` has to be made constant along the small circles of the other `E_v`: replace it by its value at `pi_v(x)` near `E_v`. To be written.
3. **One text, and a reader.** Sections 2 to 4 are new and only by me; Sections 2 to 4 of [W] are only by op-knots, and I have read them.

*For Lean.* Lemmas 1', 3 and 4 are about finitely many affine functions; Lemma 2 is one induction with two pushouts. My guess for Sections 2 and 4 is 1,500 lines, and 1,000 for Lemma 2. They replace the completion of fans, the 5-sphere and the half-cubes. Lemmas 2, 3 and 4 hold in every dimension, so they may serve goal 1 as well.
