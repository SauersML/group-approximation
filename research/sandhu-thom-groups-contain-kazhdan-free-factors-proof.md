---
rg: 2
id: sandhu-thom-groups-contain-kazhdan-free-factors-proof
kind: route
title: Every vertex link of the complex is disconnected, and for random bijections its components are very good expanders
target: sandhu-thom-groups-contain-kazhdan-free-factors
requires:
  - torsion-free-nonsofic-hyperbolic-group
  - reduced-mf-kazhdan-subgroup-gate
---

**The complex** (Sandhu and Thom, Sections 2 and 3). `r = 10^6`, `h = 3*10^11`, `q = h^2 + 1`. `D(5,q)` is a `q`-regular bipartite graph of girth at least 10 on points `x` in `F_q^5` and lines `l_i`, `i` in `F_q^5`, where `i` is a point of `l_i`, its mark. `I < J < F_q^5` are index sets, `J(x)` is the set of
`i` in `J` with `x` in `l_i`, without `i = x` if `x` is in `I`. `|J(x)| = s_x t_x`, with `(s_x, t_x) = (h-1, h+1)` for `x` in `I` and `(h,h)` otherwise. `K` has vertices `O, V, W` and oriented edges `A(i,u,v): V -> W`, `L(x,u,j): O -> V`, `R(x,v,k): O -> W`, for `i` in `J`, `u, v` in
`[r] = {0,...,r-1}`, `x` in `F_q^5`, `j` in `Z/s_x`, `k` in `Z/t_x`. For `x`, `i` in `J(x)` and `u, v` there is a triangle with sides `L(x,u,alpha_x(i)+v)`, `A(i,u,v)`, `R(x,v,beta_x(i)+u)`. With suitable angles `K` is locally CAT(-1), because closed reduced paths in the links have length at least `2 pi`.

## Part 1

This is the argument of Douglas and Mghirbi for OpenAI's group (Proposition 6.4 of their preprint), applied to the present complex.

**Links.** A corner at `O` joins `L(x,u,j)` and `R(x,v,k)` with the same `x`. A corner at `V` joins `L(x,u,j)` and `A(i,u,v)` with the same `u`. A corner at `W` joins `A(i,u,v)` and `R(x,v,k)` with the same `v`. So the links of `O`, `V`, `W` are disjoint unions of subgraphs `Lk(O,x)`, `Lk(V,u)`, `Lk(W,v)`.

Let `K'` be the complex with the same edges and triangles, but with vertices `O_x`, `V_u`, `W_v`, where `L(x,u,j)` goes from `O_x` to `V_u`, `R(x,v,k)` from `O_x` to `W_v` and `A(i,u,v)` from `V_u` to `W_v`. By the previous paragraph the triangles still fit. `K'` is connected, since each `O_x` is joined to each `V_u` and to
each `W_v`. `K` is `K'` with the `q^5` vertices `O_x` identified to one point, the `r` vertices `V_u` to one point, and the `r` vertices `W_v` to one point. Identifying `m` points of a connected complex to one point is, up to homotopy, the same as attaching `m-1` circles. So `G = pi_1(K') * F_k` with `k = (q^5 - 1) + 2(r-1)`.

Put `H = pi_1(K')`. `K'` has the same triangles as `K` and its links are the unions of components above, so it is locally CAT(-1), and `H` is torsion-free and word-hyperbolic. A free product of sofic groups is sofic (Elek and Szabo), and `G` is not sofic, so `H` is not sofic. As `k >= 1`, `G` maps onto `Z` and does not have property (T).

## Part 2

**Criterion.** Let `X` be a contractible locally finite simplicial complex of dimension two, in which each edge lies in a triangle, and `H` a group that acts on `X` properly and cocompactly by automorphisms. If every vertex link is connected and the smallest positive eigenvalue `lambda_1` of its normalized Laplacian is more than `1/2`, then `H` has property (T). (Zuk, C. R. Acad. Sci. Paris 323 (1996), 453--458; Ballmann and
Swiatkowski, Geom. Funct. Anal. 7 (1997), 615--645.)

We apply it to the universal cover `X` of `K'`. `X` is CAT(-1), so there is one geodesic between two points. Edges are geodesics, so an edge has two different ends, and two different edges do not have the same pair of ends. Two different triangles with the same vertices would have the same sides and give two edges with the same ends in the link of each vertex. The links have no such pair:
at `O` two corners between the same edges would have length `pi < 2 pi`, and the same at `V` and `W`. So `X` is a simplicial complex. It remains to study the three kinds of links. Each edge lies in a triangle, as follows from the degrees below.

**The links at `O_x`.** Given `(u,j)` and `(v,k)`, there is exactly one `i` in `J(x)` with `alpha_x(i) = j - v` and `beta_x(i) = k - u`. So `Lk(O,x)` is a complete bipartite graph, and `lambda_1 = 1`.

**The links at `V_u`.** They are all isomorphic to the bipartite graph `B` with vertices `(i,v)`, `i` in `J`, `v` in `[r]`, on one side and `(x,j)`, `j` in `Z/s_x`, on the other, where `(i,v)` and `(x,j)` are joined if `i` is in `J(x)` and `j = alpha_x(i) + v`. The degree of `(i,v)` is `d_i`, the number of `x` with `i` in `J(x)`; it is `q - 1` for `i` in `I` and `q` otherwise. The degree of `(x,j)` is
`r t_x`, because for each `v` there are `t_x` elements `i` with `alpha_x(i) = j - v`. Let `T` be the matrix with rows `(x,j)`, columns `(i,v)` and entries `(d_i r t_x)^(-1/2)` at the edges. The eigenvalues of the normalized Laplacian of `B` are `1 +- sigma` for the singular values `sigma` of `T`, and `1`. The vector `phi = (d_i^(1/2))_(i,v)` satisfies `T*T phi = phi`.
Let `P` be the projection onto the complement of `phi`. We show `||P T*T P|| < 1/5` with very high probability. Then the second singular value is less than `0.45`, so `B` is connected and `lambda_1 > 0.55`.

*Independent pieces.* `T*T = sum_x T_x* T_x`, where `T_x` consists of the rows `(x,j)`, `j` in `Z/s_x`. Given `x`, a column has at most one nonzero entry in these rows. So the rows of `T_x` have disjoint supports, and `||T_x* T_x|| <= max_j (sum of the squares of the entries of the row (x,j)) <= 1/(q-1)`. The matrices `Y_x = P T_x* T_x P` are positive, independent, and of norm at most `1/(q-1)`.

*Mean.* Let `N = s_x t_x`, `t = t_x`. For a uniform bijection and `i != i'` in `J(x)`, `alpha_x(i) - alpha_x(i')` is `0` with probability `(t-1)/(N-1)`, and has each given nonzero value with probability `t/(N-1)`. As `r <= s_x`, different `v, v'` in `[r]` are different mod `s_x`. So the matrix of the probabilities that `alpha_x(i) + v = alpha_x(i') + v'` is, on `J(x) x [r]`,

    c E (x) E_r + 1 (x) (1 - c E_r) - (E - 1) (x) 1 / (N-1),      c = t/(N-1),

where `E` and `E_r` are the matrices with all entries `1` on `J(x)` and on `[r]`. The last two terms together are at most `2` in the order of selfadjoint matrices. Multiply the entries by `(d_i d_(i'))^(-1/2)/(r t_x)` and sum over `x`. As `t_x >= h - 1`, and `i` lies in `J(x)` for `d_i` points `x`, this gives

    E(T*T) <= sum_x (r(N_x - 1))^(-1) w_x w_x* (x) E_r  +  2/(r(h-1)),      w_x = (d_i^(-1/2) 1_(i in J(x)))_i,

where `N_x = |J(x)| >= q - 2`. Let `g` be a unit vector orthogonal to `phi`. Only its average over `v` matters for the first term. So the first term gives at most `(q-3)^(-1) sum_x |<w_x, g_0>|^2` for a vector `g_0` on `J` with `||g_0|| <= 1` and `sum_i d_i^(1/2) g_0(i) = 0`. Put `y_i = d_i^(-1/2) g_0(i)`, extended by `0` to `F_q^5`. So `||y||^2 <= 1/(q-1)`, `sum_i d_i y_i = 0`, and
`sum_x |<w_x, g_0>|^2 = ||N_0 y||^2`, where `N_0` is the incidence matrix (points against lines) of the graph of the sets `J(x)`. On vectors supported in `J` it is the incidence matrix `N_1` of `D(5,q)` minus a part of a matching, which has norm at most `1`.

The second largest eigenvalue of `D(5,q)` is at most `2 q^(1/2)` for odd `q` (Gupta and Taranchuk, https://arxiv.org/abs/2207.04629v2, Theorem 1.4; for odd `q` the graph is connected). Their equations are the ones used by Sandhu and Thom up to the signs of some coordinates. So `||N_1 y'|| <= 2 q^(1/2) ||y'||` if `y'` has sum `0`. The sum of the `y_i` is `(1/q) sum_(i in I) y_i`, because `sum_i d_i y_i = 0`. Its absolute value is at most `q^(-1) q^(5/2) ||y||`, so the
constant part of `y` has norm at most `||y||/q`, and `N_1` multiplies the norm of constants by `q`. Together `||N_0 y|| <= (2 q^(1/2) + 2) ||y||`. So

    || E sum_x Y_x || <= (2 q^(1/2) + 2)^2 / ((q-3)(q-1)) + 2/(r(h-1)) <= 5/q + 2/(r(h-1)) < 10^(-17).

*Concentration.* The matrix Chernoff bound (Tropp, Found. Comput. Math. 12 (2012), 389--434, Theorem 1.1): for independent positive matrices of size `d` and norm at most `R`, whose sum has mean of norm at most `mu`, the sum has norm at least `tau >= mu` with probability at most `d (e mu / tau)^(tau/R)`. Here `d = r |J| < 10^121`, `R = 1/(q-1)`, `mu = 10^(-17)`, `tau = 1/5`. As `e mu/tau < 10^(-15)` and
`tau/R = (q-1)/5 > 10^22`, the probability is less than `10^(121 - 15*10^22)`.

**The links at `W_v`.** The same argument, with `beta_x`, `s_x` and `t_x` in place of `alpha_x`, `t_x` and `s_x`; here `r <= t_x` and `s_x >= h - 1` are used.

So with probability more than `1 - 10^(-10^20)` all vertex links of `K'` are connected with `lambda_1 > 1/2`, and `H` has property (T).

## Part 3

This is Ersoy's argument. Write `G = H * F_k` with a free basis `x_1, ..., x_k` of `F_k`, `k >= 1`. The endomorphism that is the identity on `H` and sends each `x_i` to `x_i^2` is injective, by the normal form in the free product `H * <x_1> * ... * <x_k>`. Its image `G_1` is proper, because it lies in the kernel of the
homomorphism `G -> Z/2` that is trivial on `H` and sends each `x_i` to `1`. Iterating gives `G > G_1 > G_2 > ...` with all `G_n` isomorphic to `G`, so not sofic.

**The consequence.** `H` is infinite, because it is not sofic. MF of the reduced algebra passes to subgroups (`reduced-mf-kazhdan-subgroup-gate`, part 1). QED
