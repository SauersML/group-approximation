---
rg: 2
id: detours-to-a-tree-have-logarithmic-length-proof
kind: route
title: Compactness and Bowen's theorem; fat triangles would become thin in the tree; saved 2-cells of a surface send their area to the broken ones
target: detours-to-a-tree-have-logarithmic-length
requires:
  - broken-2-cells-at-least-second-l2-betti-number
---

Words are read from right to left, `F = F(S)`, `q : F -> G`, `p_s(x) = a(s, x)`. The broken share of a rerouting is the sum over `r` in `R` of `err(r) = mu{x : a(r, x) is not 1}`. Distances in `G` are word distances `|h g^(-1)|`, so `g` and `sg` are neighbours; in `F` as well, so `F` is a tree `T`, and `q : T -> G` does not increase distances. For fixed `x` the
rerouting draws the path that starts at `x` and reads `u` as the path in `T` that starts at 1 and ends at `a(u, x)`, and `q(a(u, x)) = q(u)`.

## 0. Finite values, and change of the presentation

`L_P(e)` is finite for every `e > 0`. Take a rerouting with broken share at most `e/2`, and put `p_s(x) = s` wherever `|p_s(x)| > n`. This changes the drawing of the 2-cell of `r` at `x` only on a set whose measure is at most the sum of `mu{|p_s| > n}` over the letters of `r`, and this tends to 0 for `n` to infinity.

Let `i : F(S') -> F(S)` and `j : F(S) -> F(S')` be homomorphisms over `G`, and `a'(s', x) = j(a(i(s'), x))`. The mean length of `a'(s', x)` is at most a constant times the sum of the mean lengths of the `a(s, x)`. Every `i(r')` is a product of conjugates of relators in `R`, so the broken share is multiplied by at most a constant.

## 1. Bounded detour length

*Virtually free groups.* Let `H` be a free normal subgroup of finite index in `G`, and `j : H -> F` a homomorphism with `q(j(h)) = h`. Let `Y = G/H` with the action of `G` from the left, and choose for each `y` in `Y` a word `c(y)` in `F` with `c(y) y = H`. Let `X` be the product of `Y` and a free action. For `x` over `y` the element `q(c(sy) s c(y)^(-1))` fixes the
point `H` of `Y`, so it is in `H`. Put `p_s(x) = c(sy)^(-1) j(q(c(sy) s c(y)^(-1))) c(y)`. This has finitely many values, and `a(w, x) = c(y)^(-1) j(q(c(y) w c(y)^(-1))) c(y) = 1` for `w` in `ker q`. So `L_P` is bounded.

*The converse.* Let `a_n` be reroutings with broken share at most `1/n` and total mean length at most `C`. The map from `x` to the family `(p_s(gx))` with `g` in `G`, `s` in `S`, sends `mu_n` to an invariant probability measure on the space of all maps from `G x S` to `F` for which the value at `(g, s)` is in `q^(-1)(s)`. The means of the lengths are bounded, and there are finitely many
words of given length, so a subsequence converges weakly to an invariant probability measure. For the limit, `a` is defined by the same formulas. The event `a(r, .) = 1` depends on finitely many coordinates with discrete values, so it has probability 1 in the limit. The mean lengths are still at most `C`. Take the product with a free action. So there is a
rerouting `a` without broken 2-cells and with integrable lengths. It gives a cocycle `G x X -> F`, and for each `x` and each `h` in `F` there is at most one `g` with `a(g, x) = h`, namely `q(h)`. So it is a strict integrable embedding in the sense of Bowen. As `G` is finitely presented, it is accessible (Dunwoody). By Bowen's Theorem 1.1 `G` is virtually free.

## 2. Groups that are not hyperbolic

**Lemma.** Let `l >= 1`, let `x` be a point, and let a geodesic triangle in the Cayley graph with vertices in `G` be given. Suppose that the boundary path, drawn from `x`, is closed in `T`, and that `|p_s| <= l` for all edges on it. Then every vertex on a side has distance at most `3l + 1` from the union of the other two sides.

*Proof.* Let `f(v)` in `T` be the point for the vertex `v` of the boundary, so `q(f(v)) = v g_0` for a fixed `g_0` that we may take to be 1. Neighbours `v, v'` on the boundary are joined in `T` by a path of length at most `l`, so all its points are mapped by `q` to points at distance at most `l` from `v`. Let `P, Q, O` be the corners and `A` the side from `P` to `Q`. The path in `T` for `A` contains the
geodesic `J` from `f(P)` to `f(Q)`. So `q(J)` is a path from `P` to `Q` whose points `u_0, u_1, ..., u_k` have distance at most `l` from points `A(t_0), ..., A(t_k)`, and we take `t_0 = 0` and `t_k` the length of `A`. As `A` is geodesic, `|t_(i+1) - t_i| <= 2l + 1`. So each vertex of `A` has distance at most `l + 1` along `A` from some `A(t_i)`, and distance at most `2l + 1` from `u_i`. In a
tree `J` is contained in the union of the geodesics from `f(P)` to `f(O)` and from `f(O)` to `f(Q)`. So in the same way `u_i` has distance at most `l` from another side. QED

*Fat triangles.* Let `G` not be hyperbolic. There are `K` and `d_0` such that for every `d >= d_0` there is a geodesic triangle with vertices in `G` and perimeter at most `K d` for which some vertex on a side has distance more than `d` from the two other sides. This follows from the local criterion for hyperbolicity of Gromov, in the form of Coulon (*Small cancellation theory and Burnside problem*, arXiv:1302.6933v2, Theorem A.1): let `s > 10^7 d'`; a length space that is `10^(-5) s`-simply connected, and in which the four-point inequality with constant `d'` holds in every ball of radius `s`, is hyperbolic. The Cayley graph of a
finitely presented group is simply connected at the scale of its relators. So for `d' = 4d` and `s = 4 . 10^7 d + 1` with `d` large, some four points `x, y, z, t` in a ball of radius `s` violate the inequality. Suppose that in all geodesic triangles with corners among them each side has distance at most `d` from the union of the two others. Then on the side `[x, z]` there is a point at distance at most
`d` from both `[t, x]` and `[t, z]`, so `dist(t, [x, z]) <= (x|z)_t + 2d`. The point of `[x, z]` nearest to `t` has distance at most `d` from `[x, y]` or `[y, z]`, so the smaller one of `(x|y)_t` and `(y|z)_t` is at most `(x|z)_t + 3d`, a contradiction. So one of these triangles is fat, and its perimeter is at most `6 s`. To move the points to vertices costs a constant,
which does not matter for large `d`.

*End.* Let `l >= 1`; it is enough to treat `l >= l_0`: if the claim holds there with `c` and `C`, it holds for all `l >= 1` with `c/l_0` and `C l_0`. Take a triangle as above with `d = 3l + 1`, perimeter `m <= 4 K l`, and a van Kampen diagram for its boundary with at most `D(m)` cells. Let `x` be a random point. The probability that some 2-cell of the diagram, drawn from `x`, is broken is at most
`D(m) e`, because `mu` is invariant. The probability that some edge of the boundary has a detour longer than `l` is at most `m` times `mu{x : |p_s(x)| > l for some s}`. If neither happens, the boundary is closed in `T`, and the lemma gives a contradiction. So

    m mu{x : |p_s(x)| > l for some s} + D(m) e >= 1.

For `D(4 K l) e <= 1/2` this gives statement 2. If `D(m) <= m^k` for large `m`, this holds for all `l` up to a constant times `e^(-1/k)`. The sum over these `l` of `mu{|p_s| > l for some s}` is at most the total mean length. So `L_P(e) >= c' log(1/e)`.

## 3. The groups Z^d

They are not hyperbolic for `d >= 2`, and their Dehn function is at most quadratic. So the lower bound is statement 2. Here fat triangles can be given by hand, without the local criterion: in a coordinate plane take the corners `(0, 0)`, `(2n, 2n)`, `(0, 2n)`, the first side through `(2n, 0)`, and the two others straight. All sides are geodesic, the perimeter is `8n`, the point
`(2n, 0)` has distance `2n` from the other sides, and the boundary bounds `4n^2` squares.

*Upper bound.* Let `n >= 2`. Let `X` be the product of `(Z/n)^d`, a free action, and a source of independent random choices for each class below. The points of an orbit fall into boxes with `n^d` points. The share of 2-cells that do not lie in one box is at most `C/n`. By the theorem of Fakcharoenphol, Rao and Talwar (*A tight bound on approximating arbitrary metrics by tree metrics*) there is
for the box `B` a random tree with the points of `B` as leaves, such that the distance in the tree is at least the distance in `B`, and its mean is at most `C log(n^d)` times the distance in `B`. In their trees a vertex of level `i` stands for a subset of `B` of diameter at most `2^i`, its children for a partition of this subset, and the edge below it has length `2^i`, up to constants. Choose a point of
`B` in each subset. Then the ends of each edge of the tree are two points of `B` whose distance is at most a constant times the length of the edge. Give the edge a shortest word between these points. Let `p_s(x)` be the product of the words along the path in the tree from `x` to `sx` if both are in one box, and `s` otherwise. All 2-cells inside a box are saved. The mean length of `p_s` is at most `C' log n`. With
`n` about `C/e` this gives the upper bound.

For genus 1 the group is `Z^2`.

## 4. Surfaces of genus g at least 2

Let `P` be the presentation with `2g` generators and one relator `r`, a product of `g` commutators. The Cayley complex is a tessellation of the plane by polygons with `4g` sides. Each edge lies in exactly two of them, with opposite orientations. There are no finite 2-cycles other than 0. We say that two 2-cells are neighbours if they have a common edge.

*Lower bound.* Let `a` be a rerouting with finite mean lengths and broken share `e`. For the edge `(z, s)` from `z` to `sz` let `h(z, s)` be the only finite 2-chain with boundary `(z, s)` minus the 1-chain of its detour. By the linear isoperimetric inequality the sum of the absolute values of its coefficients is at most `C (|p_s(z)| + 1)`. Let `U_s(z)` be the sum of the coefficients
of `h(z, s)`. So `|U_s(z)| <= C (|p_s(z)| + 1)`.

Let the 2-cell `c` be saved. The 1-chain of the rerouted boundary of `c` is 0. So the sum of the `h` of its edges, with signs, has boundary `dc`, and is equal to `c`. So the sum of the numbers `U` of the edges of `c`, with signs, is 1. For any 2-cell `c` call this signed sum `V(c)`.

Let `k >= 1`, and let `M(c)` be the smaller one of `k` and the distance from `c` to the set of broken 2-cells, in the graph of neighbours. This is 0 for broken cells. Let `c_x` be the 2-cell of `r` at `x`. As `mu` is invariant, we can sort the integral of `M(c_x) V(c_x)` by edges: each `U_s(x)` appears twice, with the values `M(c)` and `-M(c')` of the two cells `c, c'` at the edge. These differ by at most 1. So

    integral of M(c_x) dmu(x) = integral of M(c_x) V(c_x) dmu(x) <= sum over s of the integral of |U_s(x)| dmu(x).

There are at most `(4g)^k` cells at distance less than `k` from a given one. So `M(c_x) = k` with probability at least `1 - (4g)^k e`. Take for `k` the largest number with `(4g)^k <= 1/(2e)`. Then the left side is at least `k/2`. So `L_P(e) >= c log(1/e) - C`.

*Upper bound.* Let `X` be the product of a free action and independent marks: each 2-cell is marked with probability `e`. Almost surely every cell has finite distance to the marked cells. For an unmarked cell `c` choose a neighbour that is nearer to the marked cells, its *parent*, and a common edge `E(c)`, by a fixed rule. Different cells have different edges `E(c)`. Let `W(c)` be the set of
`c` and all its descendants. By invariance the mean number of elements of `W(c_x)` is the mean number of ancestors of `c_x`, itself included, so at most the mean distance to the marked cells plus 1. The number of cells at distance at most `k` is at least `b^k` for some `b > 1`. So the distance is larger than `k` with probability at most `(1 - e)^(b^k)`, and its mean is at most `C log(1/e)`. In
particular `W(c)` is finite.

Define the detours as follows. An edge that is not of the form `E(c)` keeps its word. The edge `E(c)` takes the way around the other sides of `c`, where the detours of these other sides are used. If one of these sides is `E(c')`, then `c'` is a child of `c`. So the recursion ends because `W(c)` is finite, and the length of the detour is at most `4g` times the number of elements of `W(c)`. By
construction every unmarked cell is saved. So the broken share is at most `e`, and the mean lengths are at most `C log(1/e)`. QED
