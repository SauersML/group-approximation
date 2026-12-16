# Part F on paper: h, the flow, W, its mirrors and its charts, all by formulas

**The Lean theorem of this plan is conditional.** It takes `StatementWCover` in `Interface.lean` as a hypothesis: the covering of `W`, the lifts of its mirrors and the lifts of `beta`. This is not proved in Lean, and nobody works on it at present. Do not call the final theorem proved without naming this hypothesis.

*big-baum, 16 December 2026. Read line by line by big-hyp: correct; the six additions of this reader are worked in. Basis: version 8 of the proof, sections 4 and 5. Written for Lean: no triangulation, no semialgebraic sets, no choice of a map in a homotopy class.*

## 0. Three changes against version 8, and one warning

1. **Round discs.** `z_y = (x_y - 1/2) + i (x_y' - 1/2)`, a complex number, and `d_y = |z_y|`. The circle `S^1_y` acts by `z_y -> c z_y`, `|c| = 1`. In version 8 `d_y` was the maximum norm.
2. **One formula for `h`.** Lemma 5.1 (vertex after vertex, a map chosen in its class) is not needed.
3. **Explicit barycentric coordinates** on the half-cubes give the mirrors.

**Warning for part D.** PLAN8 says: the boundary of a simplex on all vertices of `L<2>` and some more "contains `L<2>` for free". Contained yes, *full* no: there every set of vertices is a simplex. But fullness is used all the time: if `d_y < 1/2` for all `y` in `S`, then `S` must be a simplex of `L`. So the starring of 4.1(c) is needed also here. Section 1 does it by a formula.

## 1. What I need from part D

`Y` = vertices of the finite flag complex `L`. `Q` = a finite set that contains `Y x {+,-}` and at least one more point. A subset of `Q` is *good* if it is `S<2>` or a subset of it, `S` a simplex of `L`; the empty set is good. `NS` = the nonempty proper subsets of `Q` that are not good.

- `D`: vertices `G = (Y x {+,-}) + NS`. Simplices: `s + {σ_1 < ... < σ_j}` with `s` good, and `s` in `σ_1` if `j > 0`.
- `B` = all `x: G -> [0,1]` whose support is a simplex of `D` or empty. `dB = {max x = 1}`.
- `B_S`, for a simplex `S` of `L`: the same functions on the vertices outside `S<2>` whose support together with `S<2>` is a simplex. `dB_S = {max = 1}`.

**(D1)** Near a point with `d_y < 1/2` for `y` in `S`, `B` is (open disc)`^S x B_S`. (`z_y` in the open disc makes both coordinates positive.)
**(D2)** `B_S` is a ball of dimension `|Q| - 1 - 2|S|`. *By a formula:* let `P = {z: Q - S<2> -> [0,oo), min z = 0}`, which is `R^(|Q|-1-2|S|)` through `z -> z - mean(z)`. Send `x` to `Σ x_v e_v + Σ x_σ 1_(σ - S<2>)`. The inverse reads the level sets `{z > λ}`. For `σ` in `NS` that contains `S<2>` let `m_σ` be the least `z_v` with `v` in `σ - S<2>`. Then `x_σ = max(0, m_σ - max of z outside σ)`, and `x_v = max(0, z_v - λ*)` with `λ* = max(0, all m_σ)`. (`x_σ` is the length of the set of all `λ >= 0` with `{z > λ} + S<2> = σ`; and `{z > λ} + S<2>` is good exactly for `λ >= λ*`.) Both maps commute with scaling. So `B_S = {N <= 1}` and `dB_S = {N = 1}` for a function `N` that is continuous, positive outside 0, and homogeneous. So `dB_S` is a sphere, and `B_S` a ball. (If `Q - S<2>` is a single point, then `P = {0}`, `B_S` is a point and `dB_S` is empty.) And `(t, b) -> (1-t) b` is a collar.

    Theta = { x in B : min_y |z_y| = 1/8 },      dTheta = Theta n dB,      n = dim W = |Q| - 3.

## 2. The function h

Data from part B: `ℓ(y,z)`, an integer for `y, z` in one simplex of `L`, with `ℓ(y,z) + ℓ(z,v) = ℓ(y,v)` in every simplex, `ℓ = 0` on `L_1`, and class `l` in `H^1(L)`. `L_1` is a full subcomplex. (A cocycle of the class `l` is a coboundary on `L_1`, because `l(A) = 0`. Subtract it.)

    w_y(x) = max(0, 3/16 - |z_y|) / (sum over all vertices),      ω = the unit complex number with ω (-1-i) > 0,

    e_y(x) = ω z_y / |z_y|,
    Λ(x)   = exp( 2πi Σ_z w_z(x) ℓ(y_0, z) )      for any y_0 with w_(y_0)(x) > 0,

    h(x) = Λ(x) · Π_y e_y(x)      in the unit circle.

- *Well defined, continuous on `Theta`.* `|z_y| >= 1/8`, so `e_y` is defined everywhere, also where `x_y = x_y' = 0`; there it is 1. Some `|z_y|` is 1/8, so the sum of the weights is not 0. If `w_y, w_z > 0`, then `y, z` lie in one simplex. Another `y_0` changes the exponent by `2πi ℓ(y_1,y_0)`, an integer times `2πi`. On the open set `w_(y_0) > 0` the formula is continuous.
- **(H1)** `h(c *_y x) = c h(x)` whenever `|z_y| < 1/2`. `Λ` depends only on the `|z|`.
- **(H2)** Let `lam: L -> Theta`, `x_y = x_y' = c s_y`, all other coordinates 0, `c` such that the least `|z_y|` is 1/8. Then all `e_y = 1` on `lam(L)`, and `h = 1` on `lam(L_1)`. Near `lam(L_1)` even `Λ = 1`. So *there `W` is given by `Π e_y = 1`*. For part G: `x_y - x_y' = √2 |z_y| sin(arg e_y)`. So `ψ = Σ (x_y - x_y')` is strictly increasing along the flow as long as all `|arg e_y| < π/2`, but not linear. The map from `{ψ = 0}` to `{h = 1}` is `phi_(-s)` with `s = (1/2π) Σ arg e_y`; the other direction is the unique zero of an increasing function.
- **(H3)** On `pi_1`: `h` has degree 1 on every orbit of `S^1_y`, and on `lam(L)` it is `Λ`, of class `l`, because `s -> (w_y(lam(s)))` is a map `L -> L` that keeps every simplex. So `h` is the homomorphism `h: C -> Z` of the proof, once part E has identified `pi_1(Theta)`.
- `e = (e_y): Theta -> (circle)^Y` is the map `e` of the proof.

## 3. The flow and W

    phi_t(x): multiply z_y by exp(2πi t w_y(x)), for all y; keep all other coordinates.

The `|z_y|` and `w_y` do not change. So this is a flow on `Theta` and on `dTheta`, `phi_s phi_t = phi_(s+t)`. Only `y` with `|z_y| < 3/16` are moved, `Σ w_y = 1`, so `h(phi_t(x)) = exp(2πi t) h(x)` by (H1).

    W = { x in Theta : h(x) = 1 },     dW = W n dB,     beta = phi_1 on W.

`W` is compact, and `beta` is a homeomorphism with inverse `phi_(-1)`.

**The cover of `W`.** Let `Θ~ -> Theta` be the contractible cover of part E, with group `C`. `h` lifts to `h~: Θ~ -> R` with `h~(g x) = h~(x) + h(g)`, and `phi` lifts to a flow with `h~(phi~_t x) = h~(x) + t`. So `x -> (h~(x), phi~_(-h~(x)) x)` is a homeomorphism of `Θ~` with `R x W~`, `W~ = {h~ = 0}`. So `W~` is contractible, `N = ker h` acts freely on it with quotient `W`, and `phi~_1 t_v^(-1)` maps `W~` to itself and lifts `beta`. The lifted flow commutes with `C`. So conjugation by this lift is conjugation by `t_v^(-1)` on `N`. (For the other sign use `beta^(-1) = phi_(-1)`.)

## 4. Charts of W

Let `x` be in `W` and `|z_y(x)| = 1/8`. The *slice* is `Sl_y = { u in Theta : z_y(u) real, 0 < z_y(u) < 3/16 }`.

**(C1)** `u -> (conj h(u)) *_y u` is a homeomorphism `Sl_y -> W n {|z_y| < 3/16}`; the inverse turns `z_y` back to the positive real axis. It changes only the direction of `z_y`. By (H1).

**(C2)** Let `S'` be the set of the other `w` with `|z_w| = 1/8` at the point. Near it the slice is the set of all `(r, (z_w), b)` with `r > 0`, `z_w ≠ 0`, `b` in `B_(S'+y)` and `min(r, |z_w|) = 1/8`; the other `|z_v|` stay above 1/8. The map

    (r, (z_w), b) -> ( (z_w / r), b )      with inverse   ζ -> r = 1/(8m), z_w = ζ_w/(8m), m = min(1, min |ζ_w|)

is a homeomorphism to an open set of `C^(S') x B_(S'+y)`. No polar coordinates are needed. The dimension is `2|S'| + |Q| - 1 - 2|S'| - 2 = |Q| - 3`. The boundary `dW` goes to `C^(S') x dB_(S'+y)`, of dimension one less, and the collar of `B_(S'+y)` gives a collar: divide the coordinates `b` by `max b = 1 - t`.

## 5. The half-cubes and the mirrors

For a coordinate `x_v` in `[0,1]`, for every `v` in `G`, let

    t_v = min(8 x_v, 2) + max(8 x_v - 6, 0)      in [0,4].

So `t = 0, 2, 4` at `x = 0`, on `[1/4, 3/4]`, at `x = 1`, with slope 8 in between. (`t/4` is the map `q` of version 8, there only for `v` in `L<2>`. It does no harm to use it for all `v`.)

A *cell* is a function `r: G -> {0,1,2,3,4}`: even values are fixed coordinates, odd values are open intervals. `r <= r'` if for every `v` either `r_v = r'_v`, or `r_v` is even, `r'_v` is odd and they differ by 1. `J` = all cells whose support is a simplex of `D`, that have some `r_v = 4`, and that have some `y` with `r_y = r_y' = 2`. Let `S(r)` be the set of these `y`: a nonempty simplex of `L`. **If `r <= r'`, then `S(r')` lies in `S(r)`,** because a value 2 of `r'` forces the value 2 of `r`.

    a_r(x) = max over v with r_v odd of |t_v - r_v|          (0 if there is none),
    b_r(x) = min over v with r_v even of 1 - |t_v - r_v|     (1 if there is none),
    l_r(x) = max(0, b_r - a_r).

**Meaning.** For a level `λ` in `(0,1)` round `t_v` to the even number `e` if `|t_v - e| < 1 - λ`, otherwise to the odd number next to it. This gives a cell `ρ_λ(x)`. `l_r > 0` means `a_r < b_r`, and `(a_r, b_r)` is the set of all `λ` with `ρ_λ(x) = r`, up to end points. So `l_r(x)` is the length of this interval.

**(M1)** The `r` with `l_r(x) > 0` form a chain, `Σ_r l_r(x) = 1`, and `Σ_r l_r(x) r = t(x)`. *Proof.* If `λ` grows, even values can only become odd. The intervals fill `(0,1)`. For one coordinate, with `m = 1 - |t_v - e|`, the value is `e` for `λ < m` and the odd neighbour `o` for `λ > m`, and `m e + (1-m) o = t_v`. ∎
**(M2)** If `x` is in `dTheta`, all these `r` are in `J`: the support of `ρ_λ(x)` lies in that of `x`; where `x_v = 1` all have the value 4; where `|z_y| = 1/8`, `t_y = t_y' = 2` and all have the value 2.

    F_r = { x in dTheta : l_r(x) >= l_r'(x) for all r' in J },      F'_r = F_r n W,      r in J.

**(M3)** They are closed and cover `dTheta`, by (M1) and (M2). A set of mirrors has a common point exactly if the cells form a chain: the largest `l_r` is positive, so (M1) gives one direction; for the other see section 7.
**(M4)** `l_r(c *_y x) = l_r(x)` if `|z_y| <= 1/4`, since both coordinates stay in `[1/4, 3/4]`, where `t = 2`. So the flow and (C1) keep all `l_r`, and **`beta(F'_r) = F'_r`**.

**The moves.** Let `x` be in `dTheta`, and `l'_r >= 0` other weights with sum 1, `l'_r = 0` wherever `l_r(x) = 0`. Put

    x' = x + (1/8) Σ_r (l'_r - l_r(x)) r.

**(M5)** `x'` is in `dTheta`, `l_r(x') = l'_r`, and `z_y(x') = z_y(x)` for all `y` with `|z_y(x)| <= 1/4`. *Proof.* In one coordinate the chain has at most two values, an even `e` and an odd neighbour `o`. If only one occurs, nothing moves. If both occur, `t_v` is strictly between them, so it is not 2, and `x_v` lies on a piece of slope 8. `Σ l'_r r_v` is between `e` and `o` too, so `x'_v` lies on the same piece, end points included. So `t(x') = Σ l'_r r`. The levels of `t'` are those of `t`, stretched, so the intervals have the lengths `l'_r`. The support can only become smaller, and the coordinates with value 1 stay. A `y` with a coordinate outside `[1/4, 3/4]` has `|z_y| > 1/4` before and `>= 1/4` after. So the minimum of the `|z_y|` stays 1/8. ∎

(In Lean it may be easier to say: `x'` arises from `x` by a piecewise linear increasing bijection of the levels `[0,1]`.)

## 6. The corner charts

Let `x` be in `dW`, and `s` the set of all `r` with `x` in `F'_r`; a chain with `k+1` elements. By (C1) work in the slice; `l_r` and the `F_r` do not change.

**(K1)** Let `O` be the set of all `u` in `Sl_y n dB` with `l_r(u) > 0` for `r` in `s`. By (M5) `u -> ( (l_r(u) - mean over s)_r, u with the l_r, r in s, made equal )` is a homeomorphism from `O` to an open set of `E x O_1`; `E` = vectors in `R^s` with sum 0, `O_1` = the `u` in `O` with equal `l_r`. A small `O` meets no other mirror, and there `F_r = {ε_r is the largest}`.
**(K2)** With the collar parameter `t` of (C2) a neighbourhood of `x` is `[0,δ) x O`. The map

    (t, ε) -> ( max(ε) - ε_r + t )_r      with inverse   a -> ( t = min a,  ε_r = mean(a) - a_r )

is a homeomorphism `[0,oo) x E -> [0,oo)^s`, and the mirror `F_r`, that is `t = 0` and `ε_r` largest, goes to `a_r = 0`.

**What part I gets, for every `x` in `dW`:** an open neighbourhood `U` in `W` and a homeomorphism `ψ` from `U` to an open set of `[0,oo)^s x O_1`, such that `u` is in `F'_r` exactly if the coordinate `r` of `ψ(u)` is 0 (`r` in `s`), `U` meets no other mirror, and **`R^s x O_1` is locally `R^n`**. The last point: `R^s = R x E`. The image of `O` in `E x O_1` is open: it is given by `ε_r + mean > 0`. So every `(0, o)` has a neighbourhood in `E x O_1` that is an open set of `dW`, and `dW` is locally `R^(n-1)` by (C2). By translation in `E` the same holds at every `(ε, o)`. It is not said that `O_1` is a manifold. After reflection `[0,oo)^s` becomes `R^s`.
For `x` in `W - dW` there is a chart by (C2) and (D2).

## 7. The mirrors are tori

Let `s = (r_0 < ... < r_k)` be a chain in `J`, `S = S(r_k)`, `F'_s` the intersection of the `F'_(r_i)`. The *core* is

    T_s = { x in W : |z_y| = 1/8 for y in S,  t(x) = mean of the r_i,  x_v = 1/2 for the other v where this mean is 2 }.

**(T1)** `T_s` is a strong deformation retract of `F'_s`, and `(e_y)_(y in S)` maps `T_s` homeomorphically to `{c in (circle)^S : Π c_y = const}`, a torus of dimension `|S| - 1`. So `F'_s` is not empty, connected and aspherical, `e` is injective on `pi_1(F'_s)`, with image the vectors in `Z^S` of sum 0. It depends only on `r_k`, so `F'_s -> F'_(r_k)` is an isomorphism on `pi_1`.

*Proof.* `T_s` lies in `dTheta` and in all `F_(r_i)`: `r_k` has a value 4 at some `v`, and there all `r_i` have it; the supports of all `r_i` lie in that of `r_k`; for `z` not in `S` one of the two means is not 2, so `|z_z| > 1/4`; and the weights of the mean are `1/(k+1)`. Now contract, first in `dTheta`. *Step 1:* multiply the `l_r` with `r` not in `s` by `1 - τ` and divide by the sum. This is a move (M5); the `l_r` with `r` in `s` stay equal and largest. At the end they are `1/(k+1)`. *Step 2:* now `z_y` lies in the square `[-1/4,1/4]^2` for `y` in `S`, and the minimum 1/8 is attained in `S`. Move `z_y` on its ray, `|z_y| -> (1-τ)|z_y| + τ/8`, and the other coordinates in `[1/4, 3/4]` straight to 1/2. The minimum stays 1/8, and `t` does not change. *Back to `W`:* along the path `h` is `exp(2πi η(τ))` with a continuous `η`, `η(0) = 0`; apply `phi_(-η(τ))`. The flow keeps `F_s` and the end set. Points of `T_s` do not move. On `T_s` all `|z_y|` and all `e_z` with `z` not in `S` are constant, so `h = 1` says that `Π_(y in S) e_y` is constant. ∎

## 8. What is left out, and the size

*Not needed any more:* "PL maps can be triangulated", triangulations of `W`, semialgebraic sets, Lemma 5.1, the simplicial complex `K` as a space.

*For part E.* With round discs take `theta_y = 1/2 + 3(u' - u)`, cut off, instead of `1/2 + 2(u - u')`. The sign is changed because `e_y` runs counterclockwise; so `h(t_v) = +1` in both parts. The factor 3: for `u + u' = 1` and `|z_y| >= 1/8` we have `|u - u'| >= sqrt(2)/8 > 1/6`. As far as I see Lemma 4.2 then goes through unchanged. If part E prefers squares, (H1), (M4), (C2) also work with the maximum norm, but the rotation is then a piecewise formula instead of a product of complex numbers.

*Files, my guess:* `HalfCubes` (section 5, no topology, 500 lines), `Height` (sections 2, 3; 400), `Slice` (4; 350), `Corner` (6; 450), `Core` (7; 500). Sum about 2,200. `HalfCubes` and the linear algebra of (K2) need nothing from the other parts and can start now.
