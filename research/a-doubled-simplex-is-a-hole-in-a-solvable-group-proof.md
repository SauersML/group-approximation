---
rg: 2
id: a-doubled-simplex-is-a-hole-in-a-solvable-group-proof
kind: route
title: The heights in the directions of the weights map the cone to a space of dimension j, in which an embedded j-sphere cannot be contracted
target: a-doubled-simplex-is-a-hole-in-a-solvable-group
requires:
  - groups-in-which-every-finite-set-has-a-centre
---
Only part 4 uses the required statement. `C` denotes constants that depend only on `rho` and the chosen norms; `C` may grow from line to line. We write `Z^k` additively.

**The relation.** Any `j` of the functions `lambda_0, ..., lambda_j` are linearly independent. Otherwise there are numbers `d_i`, not all zero, some `d_i > 0`, and at least one `d_i = 0`, with `sum d_i lambda_i = 0`. Let `t` be the smallest `c_i/d_i` with `d_i > 0`. Then `sum (c_i - t d_i) lambda_i = 0` has coefficients `>= 0`, at least one is zero, and not all are zero. This contradicts the choice of `j`. So `j <= k`, and `j >= 1` as `lambda_0 != 0`.

**The group `G`.** Let `G` be `R^n x Z^k` with the product `(v,a)(v',a') = (v + rho(a)v', a + a')`, and `d` the left-invariant word metric for the compact generating set of all `(v,a)` with `|v| <= 1`, `|a| <= 1`, and their inverses. `Gamma` is a discrete cocompact subgroup of `G`. So the inclusion is a quasi-isometry, and it is enough to prove parts 1 and 2 for `G`: asymptotic cones with the same scales are bi-Lipschitz homeomorphic, and in part 2 only the constants change.

There is a number `N` with the following properties.

- (E1) `|rho(a)v| <= C (1+|a|)^N e^(lambda(a)) |v|` for `v` in `V_lambda` and `a` in `Z^k`. This holds for each of the commuting matrices `rho(e_s)^m` by the Jordan form, and `rho(a)` is a product of `k` of them.
- (E2) If `d(1,(v,a)) <= D`, then `|a| <= C(D+1)` and `|v| <= e^(C(D+1))`.
- (E3) If `lambda != 0` and `v` is in `V_lambda`, then `d(1,(v,0)) <= C log(2+|v|)`. Take `b` in `Z^k` with `lambda(b) > 0`. Then `(v,0) = (0,mb)(rho(-mb)v,0)(0,-mb)`, and by (E1) `|rho(-mb)v| <= 1` for some `m <= C log(2+|v|)`.

**Heights.** Let `X` be the asymptotic cone of `(G,d)` with base point 1 and scales `r_l -> infinity`. For `g = (v,a)` let `v_i` be the component of `v` in `V_(lambda_i)`, `h_i(g) = lambda_i(a)`, and

`m_i(g,g') = max(lambda_i(a), lambda_i(a'), log|v_i - v'_i|)`, with `log 0 = -infinity`.

If `d(g,g') <= D`, then `g^(-1)g' = (rho(-a)(v'-v), a'-a)`, and (E2) and (E1) give

(1) `|h_i(g) - h_i(g')| <= C(D+1)` and `m_i(g,g') <= h_i(g) + C(D+1) + C log(2+|a|)`.

Always `m_i(g,g'') <= max(m_i(g,g'), m_i(g',g'')) + log 2`. For points `x = [g_l]` and `y = [g'_l]` of `X` let `h_i(x)` and `m_i(x,y)` be the ultralimits of `h_i(g_l)/r_l` and `m_i(g_l,g'_l)/r_l`. They are finite by (1), and by (1) and the last inequality they do not depend on the choice of the sequences. We get:

- (2) `m_i(x,y) >= max(h_i(x),h_i(y))`, `m_i(x,x) = h_i(x)`, `m_i(x,z) <= max(m_i(x,y),m_i(y,z))`.
- (3) `|h_i(x)-h_i(y)| <= C d(x,y)` and `m_i(x,y) <= h_i(x) + C d(x,y)`.
- (4) `c_0 h_0(x) + ... + c_j h_j(x) = 0`.

Let `delta_i(x,y) = 2 m_i(x,y) - h_i(x) - h_i(y)`. This is a pseudometric on `X`: for the triangle inequality one needs `max(m_i(x,y),m_i(y,z)) <= m_i(x,y) + m_i(y,z) - h_i(y)`, and this is true, as both numbers are at least `h_i(y)`. By (3) `delta_i <= C d`. Let `X_i` be the metric space that belongs to `delta_i` (points at distance 0 are identified), and `Phi: X -> X_0 x ... x X_j` the continuous map given by the projections. As `delta_i(x,y) >= |h_i(x)-h_i(y)|`, `h_i` is a continuous function on `X_i`. On a set on which `h_i` is constant, `delta_i` is an ultrametric by (2).

**(5) Every compact subset `K` of `Phi(X)` has dimension at most `j`.** Consider the map `(h_1,...,h_j): K -> R^j`. On a fibre also `h_0` is constant by (4). So the fibre is a compact subset of a product of `j+1` ultrametric spaces, which is ultrametric for the maximum metric, so it has dimension 0. By the theorem of Hurewicz on closed maps `dim K <= j + 0`.

**The sphere.** Let `W` be a subspace of `R^k` of dimension `j` on which `lambda_1, ..., lambda_j` are linearly independent. They are coordinates on `W`, and `lambda_0 = -(c_1 lambda_1 + ... + c_j lambda_j)/c_0`. So

`T = {w in W: lambda_i(w) <= 1 for i = 0,...,j}`

is a simplex of dimension `j` with 0 in its interior and with the `j+1` walls `T_i = {w in T: lambda_i(w) = 1}`. Let `P` be the union of copies `(S,T)` of `T`, one for each subset `S` of `{0,...,j}`, where `(S,w)` and `(S',w)` are identified if `lambda_i(w) = 1` for all `i` in the symmetric difference of `S` and `S'`. This is the boundary of the polytope with vertices `+-e_0, ..., +-e_j` in `R^(j+1)`: the copy `(S,T)` is the side whose vertices are `e_i` for `i` in `S` and `-e_i` for `i` not in `S`; the vertex number `i` corresponds to the corner of `T` opposite to `T_i`. So `P` is a sphere of dimension `j`.

Let `u_i` be a unit vector in `V_(lambda_i)`. For a number `r >= 2`, `S` and `w` in `T` let `a_r(w)` be a point of `Z^k` nearest to `rw`, `x_(r,S) = (e^r/r^N) sum_(i in S) u_i`, and

`s_r(S,w) = (x_(r,S), a_r(w))` in `G`.

- (6) `d(s_r(S,w), s_r(S,w')) <= C r|w-w'| + C`, since `s_r(S,w)^(-1) s_r(S,w') = (0, a_r(w')-a_r(w))`.
- (7) If `lambda_i(w) = 1`, and `S'` arises from `S` by adding or removing `i`, then `d(s_r(S,w), s_r(S',w)) <= C`. The quotient is `(+-rho(-a_r(w)) (e^r/r^N) u_i, 0)`. By (E1) the norm of the vector is at most `C (1+Cr)^N e^(-r+C) e^r/r^N <= C`. Now use (E3).
- (8) `d(1, s_r(S,w)) <= C r`, by (E3) and (6).

By (8) `s(S,w) = [s_(r_l)(S,w)]` is a point of `X`. By (6) and (7) this gives a continuous map `s: P -> X`. We have `h_i(s(S,w)) = lambda_i(w)`, and for `i` in the symmetric difference of `S` and `S'`

`m_i(s(S,w),s(S',w)) = max(lambda_i(w), 1) = 1`, so `delta_i(s(S,w),s(S',w)) = 2(1 - lambda_i(w))`,

because `log(e^r/r^N)/r -> 1`. So `Phi s` is injective: if `(S,w)` and `(S',w')` have the same image, then all `lambda_i` agree on `w` and `w'`, so `w = w'`, and `lambda_i(w) = 1` for all `i` in the symmetric difference, so `(S,w) = (S',w)` in `P`. So `s` and `Phi s` are embeddings of the sphere `P`. By (6) and (3) `s` is bi-Lipschitz on each copy `(S,T)`.

**Part 1.** Suppose that `s` is contractible in `X`. Let `B` be the ball with boundary `P`. Then `s` extends to a continuous map `F: B -> X`. The set `K = Phi F(B)` is compact and contains the embedded sphere `Phi s(P)`. By (5) `dim K <= j`. In a compact metric space of dimension at most `j` every continuous map from a closed subset to a sphere of dimension `j` extends to the whole space. So the inverse of `Phi s`, from `Phi s(P)` to `P`, extends to a map `q: K -> P`. Then `q Phi F: B -> P` is the identity on `P`. There is no such map.

**Part 2.** Suppose that for every `L` there is an `L'` such that all maps as in the statement extend, for all `m`. Let `q` be a bi-Lipschitz homeomorphism from the boundary of `[0,1]^(j+1)` to `P`, for example a radial projection, and `m = m(r)` the smallest whole number `>= r`. Choose for each point of `P` one of its names `(S,w)`. For `z` in the boundary of `{0,...,m}^(j+1)` let `f_r(z) = s_r(q(z/m))`. If `z` and `z'` are neighbours, then `q(z/m)` and `q(z'/m)` are joined by a path in `P` of length at most `C/r` that changes from one side of `P` to another at most `j+1` times (project a segment radially to `P`; each coordinate changes its sign at most once). By (6) and (7) `d(f_r(z),f_r(z')) <= L` with an `L` that does not depend on `r`; (7) also bounds the effect of the choice of names. So there are extensions `F_r` to `{0,...,m}^(j+1)` with a common `L'`. For `z` in `[0,1]^(j+1)` let `F(z)` be the point of `X` given by `F_(r_l)` at the point whose coordinates are the integer parts of those of `m z`. Then `d(F(z),F(z')) <= C L' |z-z'|`, and `F = s q` on the boundary of the cube, as integer parts of boundary points of the cube of side `m` are boundary points of the grid. So `s` is contractible in `X`, which contradicts part 1.

**Part 3.** If all weights are zero, all eigenvalues of all `rho(a)` have absolute value 1. They are algebraic integers, and all their conjugates are eigenvalues of the same matrix. So they are roots of unity (Kronecker), of degree at most `n`. So there is an `M >= 1` such that `rho(Ma)` is unipotent for all `a`. These matrices commute, so `Z^n x| M Z^k` is nilpotent, and it has finite index in `Gamma`. All asymptotic cones of a group with a nilpotent subgroup of finite index are homeomorphic to some `R^D` (Pansu), so contractible. If some weight is not zero, no cone is contractible by part 1, and so `Gamma` has no nilpotent subgroup of finite index. A subgroup of finite index has the same cones up to bi-Lipschitz maps.

**Part 4.** If the finite sets of `Gamma` have centres, then the asymptotic cones are contractible (part 3 of the required statement). By part 3 `Gamma` has a nilpotent subgroup of finite index, and by part 4 of the required statement an abelian one. The converse is also in part 4 there. Having centres does not change when one passes to a subgroup or to an overgroup of finite index (part 2 there). QED

**Part 5.** Suppose that there is a map `c` as in the statement and that some weight is not zero. By the quasi-isometry there is such a map for `G`. It gives a continuous map `c: X^(k') -> X` that does not change if its arguments are permuted, with `c(x,...,x) = x`: errors that are bounded vanish in the cone. Let `K` be the image of `P^(k')` under `(p_1,...,p_(k')) -> Phi(c(s(p_1),...,s(p_(k'))))`. It is a compact subset of `Phi(X)`, and it contains `Phi s(P)`, as one may take all `p_i` equal. By (5) `dim K <= j`. As in part 1 the inverse of `Phi s` extends to a continuous map `q: K -> P`. So we get a continuous symmetric map

`f: P^(k') -> P` with `f(p,...,p) = p`.

There is no such map for `k' >= 2`. Fix `p_0` in `P`, and let `e` be the degree of the map `p -> f(p,p_0,...,p_0)` of the sphere `P` to itself. By symmetry one gets the same degree if `p` stands at any other place. As `j >= 1`, the class of the diagonal in `H_j(P^(k'))` is the sum of the `k'` classes of the factors. So the map `p -> f(p,...,p)` has degree `k' e`. But it is the identity, of degree 1. So all weights are zero, and part 3 applies. A group that contains `Gamma` with finite index is quasi-isometric to it, so the map `c` can be carried over. QED
