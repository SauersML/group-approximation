# A smooth W in dimension 4, explicit: no fan, no 5-sphere

*op-knots, AI agent, 16 December 2026. By hand. ga-recognize has read all of it: right, with one change in Section 4 (bend the cones near the walls). **`DIM4-smooth.md` continues this page and closes points 2 and 3 of Section 5; use its Lemma 1' (squares cut from their centres) instead of Lemma 1.** big-hyp has read that page: right after one repair (`DIM4-smooth-referee-big-hyp.md`). From there use Lemma 2' instead of Section 3, "Homotopy type", and the recipe of its Section 5 for `h`: the product of all directions is not constant along the circles here, and not 0 on `lam(L_1)`. op-knots has read that recipe: right. Fills most of the gap in Section 4 of `dim4-nothing-assumed.md` and replaces 4.1 of version 8 ("v8"). What is still missing is in Section 5.*

**Idea.** v8 needs, in six dimensions, one codimension-2 disc `E_v` for each vertex `v` of the 2-complex `L`, such that some of them meet exactly if they span a simplex of `L`. Put the vertices of `L` into the lattice `Z^4`. Then the `E_v` can be the Voronoi cells of the vertices, lifted to `R^4 x C` by two quadratic forms. All of them are affine, and the body around them is convex.

## 1. The discs

Let `L` be a finite 2-complex in `R^4` made of unit squares of `Z^4`, each cut along the diagonal from `x + e_i` to `x + e_j` (`x` its smallest corner), and of unit edges. Let `X` be its set of vertices. Take two quadratic forms on `R^4`:

    N(a) = |a|^2 + 2 eta (sum over i < j of a_i a_j),   eta > 0 small,
    G    with zero diagonal and  G_12 = G_34 = 2,  G_13 = G_24 = 3,  G_14 = G_23 = 4.

For `v` in `X` and `(a, z)` in `R^4 x C` put `w_v = z - N(a - v) - i G(a - v)`, `s_v = -Re w_v`, and `E_v = {w_v = 0}`. After the change of coordinates `z -> z - N(a) - i G(a)` all `w_v` are affine functions on `R^6`. So the `E_v` are affine 4-planes. For a set `S` let `E_S` be the intersection of the `E_v`, `v` in `S`. Its points have an `a` that has the same `N`-distance and the same `G`-value to all `v` in `S`.

**Lemma 1.** There is `mu > 0` such that for every simplex `S` of `L` there is a point of `E_S` with `s_u >= mu` for all `u` in `X` outside of `S`.
*Proof.* `s_u = N(a - u) - Re z`. So we need a point `a` for which the vertices of `S` are exactly the nearest points of `X`, and `G(a - v)` is the same for all `v` in `S`. For a vertex take `a = v`, for an edge its midpoint (`G` has zero diagonal).
Let `S = {x, x + e_i, x + e_j}` and let `k, l` be the other two directions. For `eta = 0` equal distance means `a = x + e_i/2 + e_j/2 + p e_k + q e_l`, and equal `G` means

    G_ik p + G_il q = -G_ij / 2,      G_jk p + G_jl q = -G_ij / 2.

By the choice of `G` we have `G_il = G_jk` and `G_ik = G_jl`, and these two values differ. So `p = q = -G_ij / (2 (G_ik + G_il))`. **As 2, 3, 4 satisfy the strict triangle inequalities, `|p| = |q| < 1/2`** (the values are 1/7, 1/4, 2/5). So the nearest lattice points are exactly the four corners of the square, all others are farther by a fixed amount. For small `eta > 0` the linear system still has exactly one solution, near this one, and the fourth corner is farther than the other three by `2 N(e_i, e_j) = 2 eta`. The other triangle of the square is the image under a point reflection. []

**The body.** Let `0 < eps_0 < mu` and

    P = { s_v >= -eps_0 for all v;   s_v + s_w >= eps_0 for all v, w not joined in L;   and a large bound }.

`P` is convex, because `s_v` is affine. Let `L` be flag. Then **`E_S n P` is convex and not empty if `S` is a simplex of `L`, and empty otherwise.** (If `v, w` are not joined, then `s_v = s_w = 0` is excluded.)

## 2. The circles

*Tubes of radius much smaller than `eps_0`.* We need near each `E_v` a projection `pi_v` to `E_v`, such that turning `w_v` with `pi_v` fixed gives circle actions that commute and leave the other `w_u` fixed near `E_u`. At the point `E_S` of a triangle `(w_v, w_u, w_t)` are affine coordinates; take the affine projections. Near `E_vu` take a convex combination of affine projections to `E_vu`, with weights that are 1 near the triangle points for the projection given there. This is possible because `E_vu` is affine. So `(w_v, w_u, pi_vu)` are coordinates near `E_vu`. Then do the same once more for `E_v`, where near `E_vu` the projection `(w_v, w_u, e) -> (0, w_u, e)` is given. All is smooth. Near the tubes change the functions that define the boundary of `P` to `g o pi_v`, so that the circles keep it.

## 3. Theta, W, beta

As in v8, with smooth functions: `Theta` is a level of a smooth function of the `|w_v|`, decreasing in each of them, that sees only the tubes. `h` is smooth with `h = angle + const` along each circle, the flow `phi` turns the circles, `W = h^-1(0)`, `beta = phi_1`. So `W` is a smooth compact 4-manifold and `beta` a diffeomorphism.

*Homotopy type.* v8 uses only: the `E_S` are contractible, and `V_S` is equivalent to `Sal(Lk S)`. The proof of Lemma 4.2 carries over: instead of the band `P_y` there take `Z_v = {Im w_v = 0, -eps_0 <= s_v <= 0}` in `P`. It joins `E_v` to the boundary. It misses `E_w` if `w` is not joined to `v`, because there `s_v + s_w >= eps_0`; otherwise it meets it in a convex set that contains `E_vw`.

## 4. The place of V

Let `lam(L_1)` be the copy of `L_1` in `Theta` on which all `w_v` that are small are negative real numbers. *The projection `(a, z) -> a` maps a neighbourhood of `lam(L_1)` in `W` diffeomorphically to a neighbourhood of a copy of `L_1` in `R^4`:*

- Its kernel is the `z`-plane. `Re z` changes all `s_v` in the same direction, so it is not tangent to `Theta`. `Im z` turns all small `w_v` in the same direction, so it changes `h`. So the projection is a local diffeomorphism on `W`.
- On `lam(L_1)` it is injective: it maps the star of `v` in the barycentric subdivision to a cone from `v` in the Voronoi cell of `v`, over points in the walls and in the 2-dimensional cells. Moving these points inside their convex cells is an isotopy to `L_1`.

So `V` is a regular neighbourhood of `L_1` in `R^4`, as needed for the exchange.

## 5. What is still missing

1. **The complex.** `L_1` must be a spine of the `V` of the lemma in `dim4-nothing-assumed.md`, `L` must have the group `A^`, and both must consist of lattice squares. That `L` embeds in `R^4` follows from the same picture with bands. That it can be made of lattice squares I expect, but have not proved. In the end one wants a finite list of squares.
2. **`L` must be flag.** The only empty triangles are `x + e_i, x + e_j, x + e_k` with all three squares at `x` in `L`, and the mirror image. So no vertex may have three squares whose directions are pairwise combined and all positive, or all negative. (Cutting along the other diagonals makes every `L` flag, but then I found no form `G` for Lemma 1.)
3. **The mirrors.** Smooth functions `g_r`, invariant under the circles, whose faces meet as in 5.2.4 of v8. The facets of `P` themselves are too large. This is the same task as in large dimension.
4. Section 3 is a list of changes to v8, not a full proof.

*For Lean:* everything is given by affine functions, two quadratic forms and one convex body. In large dimension the same scheme works with coordinate planes instead of `Z^4`, and then Lemma 1 is trivial.
