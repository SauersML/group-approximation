---
rg: 2
id: three-vertex-cat-minus-one-complex-fixed-points
kind: claim
title: "An explicit locally CAT(-1) complex with three vertices and p^4 triangles whose group fixes a point in every Hadamard manifold, for every prime p >= 17"
distinct_from:
  sandhu-thom-groups-contain-kazhdan-free-factors: that studies the complex of Sandhu and Thom for random choices; this is a small explicit complex, and nothing is said about soficity
  two-complex-cat-minus-one-closed-4-manifold-retract: that closes up a given 2-complex to a 4-manifold; this supplies a 2-complex with a strong fixed point property
---

A *Hadamard manifold* is a complete simply connected Riemannian manifold of nonpositive sectional curvature.

**The complex.** Let `p >= 5` be a prime, `V` the space of polynomials in `X` of degree at most 2 over the field with `p` elements, and `F` the
group of pairs `(t, v)`, `t` in `Z/p`, `v` in `V`, with `(t, v)(s, w) = (t + s, v(X) + w(X + t))`. It has order `p^4` and three subgroups of
order `p`:

    U_0 = { (t, 0) },      U_1 = { (0, c X^2) },      U_2 = { (t, (X + t)^3 - X^3) }.

`K_p` has three vertices `v_0, v_1, v_2`. Its edges between `v_j` and `v_k` are the cosets `g U_i`, where `{i, j, k} = {0, 1, 2}`. Its triangles are
the elements `g` of `F`; the triangle `g` has the sides `g U_0`, `g U_1`, `g U_2`. So there are `3 p^3` edges and `p^4` triangles.

**Statement.**

1. With hyperbolic triangles of angles `pi/4, pi/3, pi/4` at `v_0, v_1, v_2`, the complex `K_p` is locally CAT(-1). So its group
   `Gamma_p = pi_1(K_p)` is infinite, torsion-free and word-hyperbolic, and `K_p` is aspherical.
2. If `p >= 17`, every action of `Gamma_p` by isometries on a Hadamard manifold, of any dimension, has a fixed point.
3. So for `p >= 17`, `Gamma_p` is not a subgroup of the fundamental group of any complete Riemannian manifold of nonpositive sectional
   curvature. Every homomorphism from `Gamma_p` to such a group is trivial.

Route: `three-vertex-cat-minus-one-complex-fixed-points-pf`.

**General form.** Part 2 holds for the fundamental group of every finite complex of triangles whose universal cover is a simplicial complex with connected vertex links of first eigenvalue
above `1/2` (normalized Laplacian, each edge weighted by the number of its triangles). The threshold `1/2` is sharp: `Z^2` acts on the triangular tiling of the plane, whose links are hexagons with first eigenvalue `1/2`.

**Credit.** Part 2 is a case of a theorem of H. Izeki and S. Nayatani, *Combinatorial harmonic maps and discrete-group actions on Hadamard
spaces*, Geom. Dedicata 114 (2005), 147--188, arXiv:math/0410019, which goes back to M.-T. Wang (J. Differential Geom. 50 (1998), 249--267): it is
enough that all vertex links of the universal cover are connected and have first eigenvalue above `1/2`. The route gives a short direct
proof by repeated averaging, which is a discrete heat flow in the sense of Gromov's paper named next. Hyperbolic groups with this fixed point property are known: M. Gromov, *Random walk in random groups*, Geom. Funct. Anal. 13 (2003), 73--146.
Close relatives of `Gamma_p` are the hyperbolic groups of Kac--Moody--Steinberg type in P.-E. Caprace, M. Conder, M. Kaluba and S. Witzel, *Hyperbolic
generalized triangle groups, property (T) and finite simple quotients*, arXiv:2011.09276. The point here is a small complex that is
locally CAT(-1) and can be written down in three lines.
