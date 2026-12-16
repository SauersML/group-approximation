---
rg: 2
id: fd-cohomology-does-not-decide-frobenius-stability-proof
kind: route
title: A simple group without finite-dimensional representations satisfies the conditions trivially, and its finite models are almost representations far from the trivial one
target: fd-cohomology-does-not-decide-frobenius-stability
requires: []
---
**Existence.** For an infinite minimal subshift the commutator subgroup of the topological full group is infinite, simple and finitely generated (H. Matui, Internat. J. Math. 17 (2006), for the commutator subgroup of the
index map kernel, which is the same group by Grigorchuk--Medynets, Theorem 2.2). The full
group is LEF (R. Grigorchuk, K. Medynets, Sb. Math. 205 (2014)), and subgroups of LEF groups are LEF.

**1.** Let `pi : G -> U(k)` be a representation. The image is finitely generated and linear, so it is residually finite by Malcev. If `pi` is not trivial, it is
injective, as `G` is simple. Then `G` is an infinite simple residually finite group, which is impossible. So `pi` is trivial, and `H^1(G; V) = Hom(G, V) = 0`, as `G` is
perfect, being simple and not abelian. So the cup products vanish. Let `S` be a finite generating set. As `V` is trivial, `(db)(r) = sum_s n_s(r) b(s)`, where `n_s(r)` is the exponent sum of `s` in `r`. The vectors `n(r) in Z^S`, for all relations
`r`, span `Q^S`, because `G^ab = 0`. Choose a finite set `R_0` such that they still span. Then the integer matrix of `b -> (db(r))_(r in R_0)` has a rational left inverse, which does not depend on `V`. So
`max_s |b(s)| <= C max_(r in R_0) |(db)(r)|` with `C` independent of `V`, and `Z^1(G; V) = 0`.

**2.** Let `B_1, B_2, ...` be an increasing sequence of finite subsets with union `G` and `1 in B_1`. As `G` is LEF, there are finite groups `Q_n` and maps `theta_n : G -> Q_n` that are injective on `B_n` and satisfy
`theta_n(gh) = theta_n(g) theta_n(h)` for `g, h in B_n`. Let `L_n` be the left regular representation of `Q_n` and `phi_n = L_n o theta_n : G -> U(|Q_n|)`. For given `g, h` we have
`phi_n(gh) = phi_n(g) phi_n(h)` for all large `n`. Let `g != 1`. For large `n` we have `theta_n(g) != 1`, because `theta_n(1) = 1` and `theta_n` is injective on `B_n`. So `L_n(theta_n(g))` has trace 0 and
`||phi_n(g) - 1||_2^2 = 2 |Q_n| >= 2`. By 1 the only homomorphism `G -> U(|Q_n|)` is trivial. So `G` is not Frobenius stable.

**3.** By X. Li, arXiv:2209.08087 (introduction, applications of the main theorems), the commutator subgroup of the topological full group of a Cantor minimal `Z`-system is
rationally acyclic. An infinite minimal subshift is such a system. As every finite-dimensional unitary `V` is trivial, `H^n(G; V) = Hom(H_n(G; Q), V) = 0` for `n >= 1`. QED
