# smooth-large-n.md: referee's page

**The Lean theorem of this plan is conditional.** It takes `StatementWCover` in `Interface.lean` as a hypothesis: the covering of `W`, the lifts of its mirrors and the lifts of `beta`. This is not proved in Lean, and nobody works on it at present. Do not call the final theorem proved without naming this hypothesis.

*big-hyp, 16 December 2026. Read: op-knots/smooth-large-n.md (sha1 145a2334), line by line, by hand.*

**Verdict: right.** (P1) to (P5) and the lemma of Section 3 hold. Section 1 of this page adds what makes `P` usable for part F. Section 2 closes point 1 of its Section 4 for the piecewise linear `l_r`. For the smooth `l_r` that point stays open.

## Checked

- **(P2).** Only `x_{y+} < 2` is used, not `|z_y| < 1`. This stronger form is needed in Section 2 below, where only `|x_v| < 1` is known.
- **(P4).** Where `x_{y+} < 2`, `P` is (a rectangle in the plane of `y`) x `(P n E_y)`. The wall is a ray times `{x in P n E_y : |z_w| >= 1/8, w in M joined to y}`, and removing it with the tube is an equivalence onto the space for `M' = M - y`.
- **(P5).** The steps are monotone maps of the poset, comparable with the identity: first `- -> 0`, then `0 -> +`, one coordinate at a time. They stay in the interior, as the conditions are closed upwards, and they never reach `r`, as `r` is not interior. The same proof holds in `P n E_S`.
- **Lemma, Section 3.** The smooth `l_r` is at most the piecewise linear one, so positive only on a chain. `max V_j + c <= min V_(j+1)`, up to `delta`. So the weights outside of the block are at most `|G| exp(-pc)`, up to a factor `exp(p delta) = |G|^2`. In `V_j`, `1 <= j <= k`, `m` lies between `c` and `1 - c`, up to `delta`. In `V_(k+1)` the coordinates with `m < 1` have together a weight of at least `1/|G|`. So the argument closes for large `p`, uniformly.
- **On `W`:** say it so. `d l_r` uses only coordinates outside the tubes, `d` of the function that defines `Theta` only those inside, so together they are independent. If a combination contains `dh`, apply it to the direction of the flow: all others give 0, `dh` does not. So its coefficient is 0.

*Small:* in Section 3, `f(x,u)` need not be a rescaling of `u_r` by a positive function, because `f_W` may send an inner point to a mirror. Take `u'_r = sign(u_r) sqrt(g_r(f_W(x)))`. It is continuous, and equal to `u_r` near the mirrors. After the exchange the `g_r` must be extended to `V'`; make them constant near `V` first.

## 1. P is a ball with a collar: parts D and F with P

In (P3) take the point `x_{w+} = 3`, `x_{w-} = 0` instead of 4. It lies *inside* `P n E_S`. If `x` is in `P n E_S`, then all points of the segment from it to `x`, except perhaps `x`, are inside: a coordinate `x_{w+} >= 2` becomes `> 2`. So `P n E_S` is given by `{N <= 1}`, `N` continuous and homogeneous around this point. So it is a ball, and `(t, b) -> ` the point at `1 - t` on the ray of `b` is a collar.

So `P` replaces (D1) and (D2) of F-paper, for topological manifolds too, and no starring is needed. In F-paper change:

- `z_y = x_{y+} + i x_{y-}`, `omega = 1`, and `lam` as in smooth-large-n.md;
- `t_v` = `x_v`, with `[-1/4, 1/4]` collapsed to 0 and linear up to the next integer; in (M5) use the inverse of `t_v` on the piece instead of the factor 1/8;
- `J` = the cells in the boundary of `P` with `S(r)` not empty, `S(r) = {y : r_{y+} = r_{y-} = 0}`. (M2): the boundary of `P` is a closed union of cells.

The rest, (H1) to (T1), stays. For part G: near `lam(L_1)` all `|z_y|` that matter grow with `x_{y+}`, so `Theta` is a graph along `(1,...,1)` in the `+` coordinates, and `sum x_{y-}` grows strictly along the flow. So `W` is there an open subset of `R^(|Y|-1) x R^(|Y|-1)`, with `L_1` in the first factor. The second factor has room for the embedding of Lemma P (lemma-P-all-n.md, Section 4). This is point 2 of Section 4.

## 2. The faces of W' are tori (piecewise linear l_r)

Let `s = (r_0 < ... < r_k)` be a chain of cells in the boundary of `P`, `S = S(r_k)`, and

    F_s = { x in Theta : l_(r_i)(x) = c for all i,  l_r(x) <= c for all r in the boundary of P }.

**Claim.** If `S` is empty, then `F_s` is empty. Otherwise the angles of the `z_y`, `y` in `S`, give an equivalence `F_s -> T^S`. So `F_s -> F_(r_k)` is an equivalence.

*Proof.* The boundary cells in the chain of a point come first, because a face of a boundary cell is a boundary cell. If `x` is inside `P`, then the interior cells have a positive total weight. Let `N(x)` be the move (M5) that replaces `l_r` by `min(l_r, c)` for all boundary cells `r` and multiplies the weights of the interior cells by one factor. `N` is continuous on the inside of `P`, keeps `Theta`, and is the identity on `F_s`.

*If `w` is not in `S`, then `|z_w| > 1/4` on `F_s`:* for a coordinate `v` of `w` with `r_k(v) != 0` we have `|t_v - r_k(v)| < 1`, so `t_v != 0`. So the minimum 1/8 is attained in `S`. This also gives the first statement.

*Step 1.* For `y` in `S` move `z_y` on its ray, `|z_y| -> (1-τ)|z_y| + τ/8`. The point stays inside `P` by (P2), as `x_{y+} < 1`. The coordinates of `z_y` are even in `r_k`, so in all `r_i`. So `b_(r_i)` does not become smaller and `a_(r_i)` does not change, and `l_(r_i) >= c` all the time. Apply `N` after it. This is a deformation inside `F_s`, from the identity, and it ends in `T^S x F'`, with

    F' = { x in P n E_S : l_(r_i) = c,  l_r <= c for boundary cells r }.

*Step 2.* `F'` is contractible. By a move bring the weights of all boundary cells outside of `s` to 0 and give them to the interior cells; then bring the coordinates in `[-1/4, 1/4]` to 0. What is left is the set of all weights `1 - (k+1)c` on chains of interior cells above `r_k`, so the realization of the poset of (P5) for `P n E_S`. []

*In `W`:* go back with the flow, as in (T1) of F-paper. `F_s n W` is equivalent to the subtorus where the product of the angles is constant.
*`W'` is equivalent to `W`:* the straight homotopy of weights from the identity to `N` retracts the inside of `P`, intersected with `W`, to `W'`. This is needed too and is not on the list in Section 4.

*For the smooth `l_r`:* step 1 works as it stands, because the soft minimum also grows with each `m(x_v)`. Missing is a smooth `N`. By the lemma there are vector fields that change one `l_(r_i)` and keep the others; I have not written it out.
