---
rg: 2
id: op-squarepeg-mod2-count-lemma-proof
kind: route
title: Section of a flat bundle over cyclic quadruples, smoothing by convolution, isotopy to an ellipse
target: op-squarepeg-mod2-count-lemma
requires: []
---
Notation as in the claim. `diam_c(t)` is the diameter of `{c(t_i)}`.

**Step 0 (zeros).** If `F_c(t) = 0` then `z0 + z2 = z1 + z3`, so the two diagonals have a common midpoint, and
`d0, d1` are perpendicular of equal length. Either `d0 != 0`, and `z0 z1 z2 z3` is a square with its corners in
this order, or `d0 = d1 = 0` and all four `z_i` are equal. In particular, if `F_c(t) = 0` and `z_i = z_{i+1}` for
some `i` (indices mod 4), all four are equal, since neighbouring corners of a square are different. A point of
`Ybar` outside `Y` has two cyclically neighbouring entries equal, so a zero of `F_c` in `Ybar \ Y` has
`diam_c = 0`. If `c` is injective, the zeros in `Y` are exactly the cyclic squares (each counted with its four
labellings, one `Z/4`-orbit).

The identity `F_c(g t) = -F_c(t)`: the first entry becomes `z1 - z2 + z3 - z0`; `(d0, d1)` becomes `(d1, -d0)`, so
the second and third entries change sign.

**Step 1 (definition).** Let `e` be admissible and `Z_e(c)` the set of zeros of `F_c` in `Ybar` with `diam_c > e`.
It equals the set with `diam_c >= e`, so it is compact, and by Step 0 it lies in `Y`. It is open in the zero set.
Choose an open `Z/4`-invariant `U` in `Y` with compact closure in `Y`, containing `Z_e(c)`, whose closure contains
no other zero of `F_c`. `X = Y/(Z/4)` is a 4-manifold and `F_c` is a section of the rank 4 vector bundle
`E = Y x_{Z/4} R^4`, where `g` acts by `-1`. Without zeros on the boundary of `U/(Z/4)` the section has a mod 2
number of zeros in `U/(Z/4)`: take a smooth section transverse to zero on `U/(Z/4)` and closer to `F_c` on the
closure than the minimum of `|F_c|` on the boundary, and count its zeros mod 2. By the usual argument (a generic
homotopy between two such sections has a compact 1-manifold of zeros) this does not depend on the choice, nor on
`U`, is additive over disjoint compact open pieces of the zero set, and does not change under homotopies of
sections without zeros on the boundary. This is `I_e(c)`. If the zeros are finite in number and transverse, `F_c` itself can be used near them, so the
count is their number mod 2. A homeomorphism `f` of `T` induces a homeomorphism of `X` (if `f` reverses the orientation, followed by
`(t0,t1,t2,t3) -> (t0,t3,t2,t1)`, which changes the sign of the third entry of `F`), and carries one section to the other up to a linear
isomorphism of the fibres; mod 2 counts are invariant under this.

**Step 2 (families).** Let `(s,t) -> c_s(t)`, `s` in `[0,1]`, be continuous and `e` admissible for every `c_s`. Then
`I_e(c_s)` is constant. Fix `s0` and `U` for `c_{s0}`. For `s` near `s0`: (a) every zero of `F_{c_s}` with
`diam >= e` lies in `U`; (b) every zero in the closure of `U` has `diam > e`. If (a) or (b) failed along
`s_n -> s0`, a limit point in the compact set `Ybar` would be a zero of `F_{c_{s0}}` with `diam >= e` outside `U`,
respectively with `diam <= e` in the closure of `U`; both are excluded. By (a) and (b), `U` computes `I_e(c_s)` for
`s` near `s0`, and `F_{c_s}` has no zeros on the boundary of `U`. So `I_e` is locally constant in `s`.

**Item 2.** Let `c_n -> c` uniformly. If for infinitely many `n` some `c_n^s = (1-s)c + s c_n` had a zero with
`diam = e`, a limit point would be a zero of `F_c` with `diam_c = e`. So for large `n` the number `e` is admissible
for all `c_n^s`, and Step 2 gives `I_e(c_n) = I_e(c)`.

**Step 3 (monotone arcs carry no cyclic square).** Let `I` be an open arc of `T`, `I != T`, and `c.v` strictly
monotone on `I`. Then `F_c` has no zero `t` in `Y` with all `t_i` in `I`. Four points of `I` in cyclic order on `T`
are, after a cyclic relabelling, in increasing order along `I`; relabelling changes `F_c` by a sign. Let
`h_i = c(t_i).v`, say increasing. Then `h0 < h1` and `h2 < h3`, so `h0 + h2 < h1 + h3`, against `z0 + z2 = z1 + z3`.

**Step 4 (uniform families).** Let `c_s`, `s` in `[0,1]`, be a continuous family of injective maps and `delta > 0`
such that for every `s` and every open arc `I` of length `delta` there is `v` with `c_s.v` strictly monotone on `I`.
Then there is `e0 > 0` such that for all `s` every zero of `F_{c_s}` in `Y` has `diam > e0`. Otherwise there are
zeros `t^n` in `Y` for `s_n -> s` with `diam -> 0`; in the limit all `c_s(t_i)` are equal, so all `t_i` are equal, and
for large `n` all `t_i^n` lie in one arc of length `delta`, against Step 3. So `I_e(c_s)`, `e <= e0`, is the count of
all cyclic squares, and by Step 2 it does not depend on `s`.

**Item 3, first part: smoothing.** Let `c` be a locally monotone Jordan curve. By compactness (Lebesgue number)
there is `delta` in `(0, 1/4)` such that every arc of length `delta` has a direction `v` with `c.v` strictly
monotone on it. Let `rho_s` be a smooth even function, positive on `(-s,s)`, zero elsewhere, with integral 1, and
`c_s = c * rho_s`, `c_0 = c`, where `rho_s(t) = rho(t/s)/s` for a fixed function `rho`. This is continuous in `(s,t)`, and `c_s` is smooth for `s > 0`. Let `I` be an arc of
length `delta/2`, contained in the middle of an arc `I'` of length `delta`, with `h = c.v` strictly increasing on
`I'`, and `s < delta/4`. For `t` in `I`, `(h * rho_s)'(t) = integral of rho_s(t-y) dh(y) > 0`, because `dh` is a
positive measure on `I'` that charges every open subinterval. So `c_s.v` is strictly monotone on `I` with
non-zero derivative. Hence `c_s` is an immersion for `s > 0` and is injective on arcs of length `delta/2`. For
parameters at distance `>= delta/2` we have `|c(t) - c(t')| >= m > 0`, and `|c_s - c| < m/2` for small `s`. So for
some `s0 > 0` all `c_s`, `0 <= s <= s0`, are injective, and Step 4 applies with `delta/2`: `c` and the smooth
embedding `c_{s0}` have the same count.

**Item 3, second part: isotopy.** Let `c` be a smooth embedding of the circle, `Om` its inner domain and `psi` a
conformal map of the unit disc `D` onto `Om`. By the theorem of Kellogg and Warschawski `psi` extends to a smooth
injective map of the closed disc with `psi' != 0`. So `c = psi o h` with a diffeomorphism `h` of the circle. The maps
`psi_r(z) = (psi(rz) - psi(0))/r = z * integral_0^1 psi'(r z u) du`, `0 <= r <= 1`, are smooth in `(r,z)`, are
injective on the closed disc with non-zero derivative, and join `psi - psi(0)` to `psi'(0) z`. A diffeomorphism of the
circle is joined to a rotation or to a reflection through diffeomorphisms (interpolate lifts to `R` linearly). So `c`
is joined, through a compact smooth family of smooth embeddings (and a translation), to a round circle run
through in one of the two senses, and further to an ellipse with axes `a != b` by a linear stretching. In a compact
family of `C^1` embeddings the unit tangents are uniformly equicontinuous, so there is a common `delta` such that on
every arc of length `delta` the tangents stay within a small angle of one of them, `v`; then `c_s.v` is strictly
monotone there. Step 4 applies.

**Item 3, third part: the ellipse** `q(z) = x^2/a^2 + y^2/b^2 = 1`, `a != b`, with bilinear form `B`. Let `m +- p`,
`m +- p'` be the ends of the diagonals of an inscribed square, `p' = ip` up to sign. From `q(m+p) = q(m-p)` we get
`B(m,p) = 0`, and `B(m,p') = 0`. As `p, p'` span the plane, `m = 0`. Then `q(p) = q(ip) = 1` gives
`(1/a^2 - 1/b^2)(p_x^2 - p_y^2) = 0`, so `|p_x| = |p_y|`: there is exactly one inscribed square, with corners
`(+-k, +-k)`. It is cyclic, since the ellipse is convex. It is a transverse zero: let `w_i` be tangent vectors to the
ellipse at the corners `z_i` with `dF = 0`. Then `w0 + w2 = w1 + w3 = 2M`. With `D_j` the variation of `d_j`:
`d0.D0 = d1.D1` and `D0.d1 + d0.D1 = 0`. Let `R` be the rotation by a right angle with `d1 = R d0` and `D1 = R D0 + w`.
Then `d1.w = 0` and `d0.w = 0`, using `Rd0.RD0 = d0.D0` and `D0.Rd0 + d0.RD0 = 0`; so `w = 0`. So the variation is
`w0, w2 = M +- P` and `w1, w3 = M +- RP`. Tangency means `B(z_i, w_i) = 0`. With `z0 = p = -z2`: `B(p,M) = 0` and
`B(p,P) = 0`; with `z1 = Rp = -z3`: `B(Rp,M) = 0` and `B(Rp,RP) = 0`. So `M = 0`. Take `p = (k,k)` and `R = i` (the other
cases are the same up to signs): `P_x/a^2 + P_y/b^2 = 0` and, with `Rp = (-k,k)`, `RP = (-P_y, P_x)`,
`P_y/a^2 + P_x/b^2 = 0`. The determinant is `1/a^4 - 1/b^4 != 0`, so `P = 0`. Hence the count is `1`.

This proves item 3. **Item 4:** if `J` has no cyclic square, the zeros of `F_J` in `Ybar` have `diam = 0` (Step 0), so
every `e > 0` is admissible and `I_e(J) = 0`. If locally monotone Jordan curves `c_n` tend to `J`, then
`I_e(c_n) = 0` for large `n` by item 2, while the total count is `1` by item 3; so for every `e` and all large `n`
there are cyclic squares of size `<= e`, and those of size `> e` count to zero. In fact there are none of size
`> e` for large `n`: a limit of such squares would be a zero of `F_J` with `diam >= e`.

**Item 5.** Chains exist by uniform continuity. Write `v_k = J(t_k)`; vertices are different points. Suppose two edges
without a common vertex, `[v_i, v_{i+1}]` and `[v_k, v_{k+1}]`, have a common point `o`. Then
`|v_i - v_k| + |v_{i+1} - v_{k+1}| <= |v_i - o| + |o - v_k| + |v_{i+1} - o| + |o - v_{k+1}| = |v_i - v_{i+1}| + |v_k - v_{k+1}| <= 2h`,
so one of the two distances on the left is at most `h`, say `|v_i - v_k| <= h` (the other case is the same). For an
arc with `i + 2 <= k`, the vertices strictly between `t_i` and `t_k` can be left out, and there is at least one,
`t_{i+1}`: a shorter chain. For a closed curve `t_i` and `t_k` are at distance `<= w(h) < 1/8`; leave out the vertices
strictly inside the shorter arc between them. On either side there is at least one such vertex, as the edges have
no common vertex; the new step has parameter length `< 1/8` and chord `<= h`. Again the chain gets shorter. Now let two edges with a common vertex `v_{k+1}` have another common point. Then
`v_k` and `v_{k+2}` lie on one ray from `v_{k+1}`, so `|v_k - v_{k+2}| <= h`, and `t_{k+1}` can be left out: for a closed curve the arc from
`t_k` through `t_{k+1}` to `t_{k+2}` has length at most `1/4`, so its length is the parameter distance of its ends, which is at most `w(h) < 1/8`. All cases
contradict that `N` is least. (Closed chains have `N >= 8`, so nothing degenerates.) The bound for the steps is the
definition of `w`.
