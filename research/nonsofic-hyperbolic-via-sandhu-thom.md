---
rg: 2
id: nonsofic-hyperbolic-via-sandhu-thom
kind: route
title: Sandhu and Thom's rank inequality on lines of the graph D(5,q) contradicts soficity of a hyperbolic group
target: torsion-free-nonsofic-hyperbolic-group
requires: []
---

**By citation**, with the proof written out in short form. Checked 2026-12-15.

- Harjas Sandhu and Andreas Thom, *An example of a non-sofic hyperbolic group*, arXiv:2610.24836v1, 17 October 2026,
  https://arxiv.org/abs/2610.24836. Preprint, not refereed. No formal proof of this theorem was found.

**Statement.** Theorem A: "There exists a finite connected triangle complex `K` with a locally CAT(-1) metric such that
`G = pi_1(K)` is torsion-free, word-hyperbolic, and non-sofic." Soficity is defined in Section 1 of the paper in the usual
way, by almost multiplicative maps from finite subsets to finite symmetric groups that move most points.

## The proof in short

Constants: `r = 10^6`, `h = 3 * 10^11`, `q = h^2 + 1` (a prime), `s = (q-1)/10`.

1. **Lines.** The Lazebnik--Ustimenko graph `D(5,q)` has girth at least 10. Its labels are affine lines in `F_q^5`. One
   perfect matching marks each line by one of its points, so lines are written `l_i` with `i` in `F_q^5`. Keep the lines with
   `i` in `J`, where the first coordinate is not `-1`. Let `I = {0,...,s-1}^5`, and for `i` in `I` delete the incidence of
   `l_i` with its own mark `i`. Let `J(x)` be the set of `i` still incident to `x`. Then `|J(x)|` is `(h-1)(h+1)` for `x` in `I`
   and `h * h` otherwise, so `J(x)` can be identified with a product `Z/s_x x Z/t_x` whose factors are both at least `r`.
2. **Interpolation.** Let `f_i` be the product Lagrange polynomial of the grid `I` at `i`, and `H_x = f(x) f(x)^T`, a matrix of
   rank at most 1 over `F_q`. Its entries have degree at most `10(s-1) < q-1`, so they sum to zero on every line. Hence the sum of
   `H_x` over the `x` with `i` in `J(x)` is `-E_ii` for `i` in `I` and `0` for `i` in `J \ I`.
3. **The complex.** `K` has vertices `O, V, W` and edges `A(i,u,v) : V -> W`, `L(x,u,j) : O -> V`, `R(x,v,k) : O -> W`, with
   `u, v` in `{0,...,r-1}`. For each `x`, each `i` in `J(x)` with coordinates `(alpha, beta)`, and each
   `u, v`, glue a triangle along `L(x,u,alpha+v) A(i,u,v) R(x,v,beta+u)^-1`.
4. **Rank inequality.** Give every edge a permutation of `n` points. Let `delta_tau` be the fraction of points moved by the
   boundary word of the triangle `tau`. Let `lambda_i` be the average fraction of points fixed by
   `A(i,u,v) A(i,u',v)^-1 A(i,u',v') A(i,u,v')^-1` over `u != u'`, `v != v'`. Put `Y_i = (A(i,u,v))_{u,v}`, of size `rn`, and
   `Z_x` = sum of `Y_i` over `i` in `J(x)`.
   - *Upper bound.* If all triangles at `x` closed up, `Z_x` would factor through dimension `n`, because `(alpha+v, beta+u)` runs
     once over the whole product. In general `rank Z_x <= n + n * (sum of delta_tau over the triangles at x)`.
   - *Lower bound.* The theorem of Alon--Hall--Knauer--Pinchasi--Yuster bounds the real rank of a 0-1 matrix from below by
     `e^2 / (sum of squared degrees - e + 4 c_4)`, where `e` is the number of ones and `c_4` the number of 4-cycles. Here this is
     `r^2 n / (2r - 1 + (r-1)^2 lambda_i)`. Each row has `r` ones and `q > r`, so Hadamard's inequality loses at most a factor 2 in
     passing to `F_q`. So
     `rank Y_i >= n (r/4 - r^2 lambda_i / 8)` for `i` in `I`.
   - *Comparison.* By step 2, minus the block sum of the `Y_i`, `i` in `I`, equals the sum over `x` of `H_x` tensor `Z_x`.
     Hence `r s^5 / 4 - q^5 <= sum delta_tau + (r^2/8) sum lambda_i`, and the left side is more than `q^5 / 5`.
5. **Geometry.** Give each triangle the hyperbolic metric with angles `pi/2` at `O` and `pi/5` at `V` and `W`. The link at `O`
   is simple and bipartite, so its cycles have at least 4 edges. The links at `V` and `W` immerse in the incidence graph, because `s_x, t_x >= r`, so
   their cycles have at least 10 edges, and so does the closed walk coming from a path between two different `A`-directions
   with the same `i`. All cycles have length at least `2 pi`, so `K` is locally CAT(-1). So `G` is torsion-free and hyperbolic, and
   each four-edge loop of step 4 is a closed local geodesic, hence nontrivial in `G`.
6. **End.** If `G` were sofic, all `delta_tau` and all `lambda_i` could be made arbitrarily small at once, for a fixed finite
   complex. That contradicts the inequality of step 4, whose left side does not depend on `n`: with defect
   `eta` in the definition of soficity it reads `q^5/5 <= 3 r^2 q^6 eta`, which fails for `eta < 5 * 10^-37`.

## What is taken from elsewhere

- The girth and regularity of `D(5,q)`: Lazebnik--Ustimenko, and Lazebnik--Ustimenko--Woldar, Proposition 2.1.
- The rank bound: Alon--Hall--Knauer--Pinchasi--Yuster, J. Graph Theory 68 (2011), Theorem 6.
- Standard facts on CAT(-1) spaces from Bridson and Haefliger's book.

**How far this was read.** The agent that landed this entry read the whole paper. The referee also read
Theorem 6 of Alon--Hall--Knauer--Pinchasi--Yuster and Proposition 2.1 of Lazebnik--Ustimenko--Woldar, and proved the girth bound directly.
