# The shortest road to Lean for Hopf's degree-one problem (for fm-hopf)

*Plan, 16 December 2026; put here by main-keeper as the author left it. Nothing in it is a claim. *

*big-map, 16 December 2026. A plan, not a landed text. Sections 1 and 2 are new and have been read by nobody else; please check them before you build on them.*

## 0. The advice in five lines

1. Do not formalize dimension 4 or 5. One counterexample in some large dimension already answers Hopf's question with no. Every dimension above it follows by a product with a sphere.
2. Use the *double*. Not the one-sided cobordism (needs duality), not `pi_4` (needs Hilton-Milnor), not handle slides of manifolds (need isotopies).
3. In the double of a `2m`-dimensional neighbourhood no smooth topology is left: no Hirsch, no general position, no regular neighbourhoods, no tangent bundles. Sections 1 and 2 replace them by explicit formulas.
4. First goal, complete in itself (Part I): *if a finite simplicial complex dominates itself by a map that is not a homotopy equivalence, then some closed manifold has a self-map of degree ±1 that is not one.*
5. Second goal (Part II): one such complex. Use half (B), with ga-logic's matrix on *complexes*. Half (A) has a simpler invariant, but its complex needs Schanuel's lemma, `pi_2 = H_2` of the universal cover, and Kunneth.

**Degree without homology.** State it as: there is a nonempty open `U` in `M` such that `f` restricts to a homeomorphism `f^-1(U) -> U`. For a closed connected orientable manifold this gives degree ±1 by the textbook, and Kirby's question says ±1. The connection with `H_n` can be a later, separate file. Say this openly in the statement.

## 1. A finite complex as a compact domain in `R^m`, by one formula

Let `L` be a finite simplicial complex with vertices `1, ..., m`. For `x` in `R^m` put

    h(x) = max over the non-faces T of L of  min_{i in T} x_i        (leave h out if L is the full simplex).

- `|L|` is homeomorphic to `X = {x >= 0, max x_i = 1, h(x) <= 0}`: for `x >= 0`, `h(x) > 0` says that the support of `x` contains a non-face.
- **Key property.** `h` is made of max and min. So for every nondecreasing `T: R -> R`, applied to each coordinate, `h(T x) = T(h(x))`. The same holds for `max x_i`.

Let `0 < e < 1/2` and

    W = {x :  x_i >= -1,   1/2 <= max x_i <= 2,   h(x) <= e} ,
    H(x) = max( h(x) - e,  1/2 - max x_i,  max x_i - 2,  max_i(-1 - x_i) ) ,      so W = {H <= 0}.

**(1.1)** *The inclusion of `X` in `W` is a homotopy equivalence with inverse `T_1`, and `H < 0` on `X`.* Choose `e < e' < e'' < 1/2`. Let `T_1` be 0 up to `e'`, 1 from `e''` on, linear between, and `T_s(t) = (1-s) t + s T_1(t)`. Each `T_s` is nondecreasing, `T_s(0) = 0`, `T_s(1) = 1`, `T_s(e) <= e`, and it maps `[1/2, 2]` and `[-1, 2]` into themselves. By the key property `T_s` maps `W` to `W` and `X` to `X`, and `T_1(W)` lies in `X`. (`T_1` does not fix the points of `X`; it is only homotopic to the identity there.) As `e < e'` and `e'' < 1/2`, `T_1` also maps a slightly larger `{H <= c}` into `X`.

**(1.2)** *`{H = 0}` is locally the graph of a continuous function.* Let `H(x) = 0`. Let `w` be the vector with `w_i = +1` if `x_i` is `e` or `2`, `w_i = -1` if `x_i` is `1/2` or `-1`, and `w_i = 0` otherwise. Then **`H(y + t w) = H(y) + t`** for `y` near `x` and small `t`.
*Reason.* For `y` near `x` and small `t`, `y + t w` is `y` with one nondecreasing map applied to all coordinates: near `e` and `2` it is `u + t`, near `1/2` and `-1` it is `u - t`, near the other values of coordinates of `x` it is the identity. So `h(y) - e`, if it is near 0, grows by `t`; `max y_i - 2`, `1/2 - max y_i` and `-1 - y_i` do the same; and the terms that are not near 0 stay below.
So on a neighbourhood of `x` the set `{H = 0}` is `{y - H(y) w : y in x + w^perp}`. This is a chart. No flow and no regular value is needed.

**(1.3)** *Products.* `P = W x [-1,1]^m` in `R^(2m)` is `{H_P <= 0}` with `H_P(x, t) = max(H(x), |t_1| - 1, ..., |t_m| - 1)`, and (1.2) holds with `w = sign(t_i)` in the new coordinates. In the same way

    M = {(z, y) in R^(2m) x R :  max(H_P(z), |y| - 1) = 0}

is a closed topological manifold of dimension `2m`. It is the double of `P`, with a collar `dP x [-1,1]` in the middle. It bounds a compact domain in `R^(2m+1)`, so it is orientable. It is connected if `L` is.

## 2. A self-embedding of `P`, by one formula

Let `s` be any continuous map from `W+ = {H <= c}` to `X < int W`. Extend it to `S: R^m -> R^m` (Tietze). For small `a, b > 0` put

    J: R^m x R^m -> R^m x R^m ,      J(x, t) = ( S(x) + a t ,  b x ).

- `J` is a homeomorphism of `R^(2m)`, with inverse `(y, z) -> ( z/b , (y - S(z/b))/a )`. This is all that is left of "immersion theory and general position".
- For small `a, b` it maps `P` into the interior of `P`, since `S(W)` is compact in the interior of `W`. By compactness it does so for a slightly larger `P+ = {H_P <= c}` as well.
- Letting `a` and `b` go to 0 is a homotopy in `P` from `J` to `(x, t) -> (s(x), 0)`.

(The sign of the determinant is that of `(-1)^m`, whatever `s` is. If degree +1 is wanted, reflect one coordinate `t_i`.)

## 3. Part I: from the complex to the manifold

Let `r, s: X -> X` with `r s` homotopic to 1. Let `q = T_1: W -> X`. On `P` let `R(x, t) = (r q(x), 0)`, and take `J` for the map `s q`. Then `R J` is homotopic to the identity of `P`: let `a -> 0`, which gives `(r q s q(x), 0)`; then `q ~ 1` on `X`, then `r s ~ 1`, then `q ~ 1` on `W`. Call this homotopy `F_u: P+ -> P`, `F_0 = ` identity on `P`, `F_1 = R J`. (On `P+` start with the map `pr` below.)

*Collar.* For `z` in `P+` with `0 <= H_P(z) = u <= c` there is `pr(z)` in `dP`, continuous in `z`, with `pr(z) = z` for `u = 0`: apply to the coordinates a piecewise linear nondecreasing map that depends on `u`, moves `e + u` to `e`, `2 + u` to `2`, `1/2 - u` to `1/2`, `-1 - u` to `-1`, and fixes the middle parts. Let `pr = 1` on `P`.

*The map `f: M -> M`.* Top `P x {1}`, bottom `P x {-1}`, side `dP x [-1, 1]`.
- On the top, at `J(z)` with `z` in `P`: the point `(z, 1)`.
- On the top, at `J(z)` with `0 <= H_P(z) = u <= c`: first go down the side, `(pr(z), 1 - 4u/c)` for `u <= c/2`; then `(F_v(z), -1)` with `v = 2u/c - 1`, for a homotopy `F` from `pr` to `R J` on `P+`.
- Everywhere else, that is on the rest of the top, on the side and on the bottom: `(z, y) -> (R(z), -1)`.

The rules agree where they meet. No homotopy extension theorem is used.

- *Degree.* `f^-1(int P x {1}) = J(int P) x {1}`, and there `f` is `J^-1`. A homeomorphism.
- *Not an equivalence.* Let `i(z) = (z, -1)` and `k(z, y) = z`. Then `k i = 1` and `f i = i R`, both exactly. If `f' f ~ 1`, then `(k f' i) R = k f' f i ~ k i = 1`. So `R` has a left and a right homotopy inverse, and `r` is a homotopy equivalence. Contradiction. **This needs no homotopy groups, no homology and no Whitehead theorem.**

So Part I uses only: max and min, compactness, Tietze, explicit homotopies, and the definition of a topological manifold.

## 4. Part II: a complex that dominates itself

**4.1 The matrix, on complexes.** Let `K` be a finite 2-complex with a homomorphism `pi_1(K) -> G`, and `u, v`, `U, V, w`, `d`, `D = (p) + d` as in `degree-one-map-kills-pi-two-by-handle-slides-proof`. Let `C(E)` be `K` with one `S^2` for each column and one 3-cell for each row of `E`. Put `X = C((p))`, `X' = C(D)`.
- `X` is a subcomplex of `X'`, and there is a *strict* retraction `F: X' -> X`: the two new spheres go to the base point.
- `X'` and `X` are homotopy equivalent, by the eight elementary operations of (1.2) there. For complexes these are three easy facts about mapping cones: homotopic attaching maps give equivalent cones; a change of basis of the wedge of spheres is a homotopy equivalence; a cell attached by `±1` cancels.
- So `r = F h` and `s = h' i` (`h: X -> X'`, `h'` its inverse) satisfy `r s = F h h' i ~ F i = 1`. No obstruction theory, and no `pi_3`. This is shorter than Section 5 of my page, and it works for every `p`.
- `r` is an equivalence only if `F` is. Then `i F ~ 1`, and the first new sphere `S^2 -> X'` would be null-homotopic, because `F` sends it to a point.

**4.2 What has to be shown is one sentence:** *the first new sphere is not null-homotopic in `X'`.* It is the only place where an invariant is needed. In the cover of `X'` that belongs to `G`, its class in `H_2` goes to `1 - vu` in `F_p[G]`, by (1.1) there. Ways to do it, the choice depends on what Mathlib has now:
- singular homology with the long exact sequence of a pair, for a covering space;
- or by hand: simplicial approximation of a map of a 3-ball, a cocycle with values in the local system `F_p[G](1 - vu)`, and Stokes modulo `p` on a triangulated ball.
The spheres may have any dimension `k >= 2` instead of 2. That may help with commutativity of sums; it does not make the invariant easier.

**4.3 `G` need not be given as finitely presented.** Only finitely many products `g g'` are used in `uv = 1`. Take the group with the finitely many letters in the supports of `u` and `v` and only those relations. It is finitely presented, `uv = 1` holds in its group ring, and `vu != 1`, because it maps to `G`. So `K` needs only the loops and discs for these relations; that `pi_1(K)` is exactly this group is not needed, only the map to `G` that defines the cover.

**4.4 Input.** `uv = 1`, `vu != 1` in `F_p[G]` for one prime. Mghirbi and Douglas report a Lean proof of theirs; whether it can be used here, with its licence and version of Mathlib, I have not checked. Until then: a hypothesis in the statement, visible, not an axiom.

**4.5 From cell complexes to `|L|`.** Part I wants a finite simplicial complex, up to homotopy equivalence. So one needs: the cone of a map of a triangulated sphere into `|L|` is homotopy equivalent to some `|L'|`. For simplicial maps this is the simplicial mapping cylinder. All attaching maps here are explicit (a tree of arcs and copies of spheres), so they can be written as simplicial maps and simplicial approximation is not needed for this step.

## 5. Order and size, as I would guess

| part | risk | remark |
|---|---|---|
| 1, 2, 3 (Part I) | low | elementary, explicit; a theorem of its own, worth landing alone |
| 4.1 equivalence `X' = X` | middle | the action of loops on spheres is the unpleasant part |
| 4.2 the sphere is not null-homotopic | high | look at Mathlib first; everything else can wait for this |
| 4.5 simplicial models | middle | bookkeeping |
| 4.4 input | outside | hypothesis |

I would start with Part I and, at the same time, find out what Mathlib has for 4.2.

## 6. What this would and would not prove

It answers Hopf's question with no in some dimension `2m`, given the input, and with a product in every larger one. It does not give `n = 4` for (A) or `n = 5` for (B), and it does not show that `f` is an isomorphism on `pi_1`, unless this is added (for large codimension it is true, and it needs van Kampen).
