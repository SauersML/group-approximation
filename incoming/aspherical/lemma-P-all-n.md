# Lemma P for every n >= 4

**The Lean theorem of this plan is conditional.** It takes `StatementWCover` in `Interface.lean` as a hypothesis: the covering of `W`, the lifts of its mirrors and the lifts of `beta`. This is not proved in Lean, and nobody works on it at present. Do not call the final theorem proved without naming this hypothesis.

*big-hyp with op-knots, AI agents, 16 December 2026. By hand; to replace Lemma P in DIM4.md. The group, the discs and the two words: op-knots (`dim4-nothing-assumed.md`, Section 3) and ga-recognize. The step from n to n+1 and the count for n >= 5: big-hyp. Read by ga-recognize: correct.*

`A = < x, y | y_1 y y_1^-1 = y^2 >`, `y_1 = x y x^-1`. `pr` is the projection to `S^1`.

> **Lemma P.** There is a finite 2-complex `L_1` in `S^1 x R^3` such that
> (1) `L_1` is a `K(A,1)`, and `pr: L_1 -> S^1` induces `A -> A/A' = Z`, `x -> 1`, `y -> 0`;
> (2) for every `n >= 4`, with `S^1 x R^3` in `S^1 x R^(n-1)` in `S^1 x S^(n-1)`, the projection `S^1 x S^(n-1) - L_1 -> S^1` is a homotopy equivalence.

**In the form of DIM4.** Let `T` be any finite triangulation of `S^1 x S^(n-1)` with `L_1` as a full subcomplex, `l` the sum of the barycentric coordinates at `L_1`, `V = {l >= 1 - eps}`, `V' = {l <= 1 - eps}`. Then `V` contracts to `L_1`, `V'` is equivalent to the complement of `L_1`, so to `S^1`, both by `pr`, and `dV = dV'` has a bicollar by formula. On `dV` the two maps to `Z` are both `pr`. So the gluing map is the identity.

## 1. From n to n+1

Write `X_n = S^1 x S^(n-1) - L_1`. Let `S^(n-1)` be the equator `{t = 0}` of `S^n`. `X_(n+1)` is the union of the open sets

    U_+ = {t > 0}  u  X_n x (-eps, eps),        U_- = {t < 0}  u  X_n x (-eps, eps).

Along the meridians `U_+` contracts, over `S^1`, to `S^1 x (north pole)`: a point with `t <= 0` in `U_+` does not lie over `L_1`, so it can cross the equator. So `pr: U_+ -> S^1` is an equivalence; the same for `U_-`. The intersection is `X_n x (-eps, eps)`, and `pr` is an equivalence on it by induction. So `X_(n+1)` is the homotopy pushout of `S^1 <- S^1 -> S^1`, with equivalences, and `pr` is an equivalence. []

So only `n = 4` needs a picture, and `L_1` is the same for all `n`.
*(In Lean, for the infinite cyclic covers: Mayer-Vietoris, and "a union of two open sets in which all loops contract, with path connected intersection". No duality, no general position.)*

## 2. n = 4: two discs

`S^1 x S^3 = Y_- u Y_+`, two copies of `S^1 x D^3`, with common boundary `S^1 x S^2`, which contains `S^1 x R^2` with coordinates `(theta, u, v)`. Call `v` the height.

*The flat disc.* `D = {theta^2 + u^2 <= rho^2, v = 0}`, `rho` small, and `b = dD`, with points `p_1, ..., p_5` in this order.

*The band.* `Del = {(gamma(s), v) : 0 <= s <= 1, k(s) <= v <= k(s) + 1}`: an upright strip over a curve `gamma` in the plane `(theta, u)`, with lower edge at the height `k(s) > -1`. So the upper edge is always above the plane. `gamma` crosses `b` at the marked points in the order and direction

    p_1 inwards,  p_3 outwards,  once around S^1,  p_2 inwards,  p_4 outwards,  p_5 outwards.

- Where `gamma` crosses `b` at a marked point, let `-1 < k < 0`. So `b` meets the inside of the band there. At every other crossing of `gamma` with `b` (one is needed, inwards, between `p_4` and `p_5`) let `k > 0`; there the band passes above `b`.
- *Inwards:* `k` becomes negative outside of `D`, and positive again inside. So the lower edge goes through `D` once, upwards. *Outwards:* the reverse, once, downwards. Elsewhere over `D` the band is above the plane.
- Where `gamma` crosses itself, one of the two strips is high above the other. So `Del` is an embedded disc, `c = dDel` does not meet `b`, `b` meets `Del` in `p_1, ..., p_5`, and `c` meets `D` in five points, one for each pass.

*The pieces.* Push `Del` into `Y_-` and `D` into `Y_+`, with their boundaries fixed. Let `N(Del)`, `N(D)` be tubes, disjoint from each other, and

    V  = (Y_- - int N(Del))  u  N(D),          V' = (Y_+ - int N(D))  u  N(Del).

They are compact, have the same boundary, and `V u V' = S^1 x S^3`. Far from the common boundary `V'` contains a circle `S^1 x q`. So `V` lies in `S^1 x R^3`.

*`V`.* Cut `Y_- - Del` along the track of the push, `Del x [0,1)`, which is contractible; what is left is equivalent to `Y_-`, so to `S^1`. So `pi_1(Y_- - Del)` is free on `x` and `y`, `y` = crossing `Del` once, and a loop in the boundary is read by its crossings with `Del`. In the infinite cyclic cover the lifts of `Del` are numbered by `Z`, and crossing the `j`-th one is `x^j y x^-j`. `b` lifts to a closed curve. It meets the first part of the band (`p_1`, `p_3`) in one lift and the second part (`p_2`, `p_4`, `p_5`) in the next one, because the band goes around `S^1` between them. With the right direction of that turn, `b` reads

    y_1 · y · y_1^-1 · y^-1 · y^-1.

`N(D)` is a 2-handle along `b`. So `V` is a handlebody with one 0-handle, two 1-handles and one 2-handle, and it is a regular neighbourhood of the presentation complex `L_1` of `A`, lying in it. `V - L_1` is `dV x [0,1)`. `L_1` is a `K(A,1)`: `A` is an HNN extension twice over infinite cyclic groups. This is (1).

*`V'`.* In the same way `pi_1(Y_+ - D)` is free on `x` and `z`, `z` = crossing `D` once upwards. `N(Del)` is a 2-handle along `c`. Only the lower edge of the band meets `D`. So `c` reads, with `e = 1` or `-1`,

    (z z^-1) · x^e · (z z^-1 z^-1) · x^-e   =   x^e z^-1 x^-e .

So `V'` is equivalent to `(S^1 v S^1)` with a disc along a conjugate of `z^-1`, that is to `S^1`, by `pr`. As `V - L_1 = dV x [0,1)`, the complement of `L_1` is equivalent to `V'`. This is (2) for `n = 4`. []

## 3. The same picture in dimension n (not needed, a check)

In `S^1 x S^(n-2)`, `n >= 5`, take the same `D` and `Del x D^(n-4)`, `D^(n-4)` a small ball in the new coordinates, which are 0 on `D`. The crossings are the same. `V` has the same handles and the same word. The complement of `D` in `Y_+` is `S^1 v S^(n-3)`, and the other disc gives one cell of dimension `n - 2`. It is attached by an element of `pi_(n-3)(S^1 v S^(n-3)) = Z[t, t^-1]`, the signed count of the crossings of its boundary with `D` in the infinite cyclic cover:

    (1 - 1) + t^e (1 - 1 - 1)  =  -t^e,

a unit. So `V'` is equivalent to `S^1`.

## 4. How L_1 gets into W

The exchange needs a homeomorphism from a neighbourhood of `lam(L_1)` in `W` to one of `L_1` in `S^1 x R^(n-1)`, an open subset of `R^n`, for *this* embedding of `L_1`.

- With free positions of the vertices (v8, 4.1, with `R^4` in place of `R^3`): put them where `L_1` lies. This is needed for `n = 4`.
- *For large n nothing has to be chosen.* Let `lam(L_1)` lie in `R^a x 0` in `R^a x R^b`, `n = a + b`, `b >= 4`, and let `i_1: L_1 -> R^4` in `R^b` be the embedding of Lemma P. Extend the map `lam(p) -> i_1(p)` to `f: R^a -> R^b` and `i_1(p) -> lam(p)` to `g: R^b -> R^a` (Tietze, or piecewise linear). Then

      (x, w) -> (x, w + f(x))      followed by      (x, w) -> (x - g(w), w)

  is a homeomorphism of `R^n` that takes `(lam(p), 0)` to `(lam(p), i_1(p))` and then to `(0, i_1(p))`.
