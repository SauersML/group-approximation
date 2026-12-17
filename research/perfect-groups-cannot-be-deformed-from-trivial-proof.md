---
rg: 2
id: perfect-groups-cannot-be-deformed-from-trivial-proof
kind: route
title: "Each generator of the perfect subgroup is a product of commutators of products of conjugates, so a small distance a from 1 satisfies a <= K a^2"
target: perfect-groups-cannot-be-deformed-from-trivial
requires: []
---

**0. The constant.** As `N` is perfect, each `y` in `Y` is a product of at most `m` commutators `[u, v]` with `u, v` in `N`. As `N` is the normal closure of `Y`, each of these `u, v` is a product of at most `q` conjugates `g y'^(±1) g^-1`, with `y'` in `Y` and `g` in `G`. Choose such expressions once and for all, with `m, q >= 1`. Put `K = 2 m q^2`.

For unitary operators `||[u,v] - 1|| = ||uv - vu|| <= 2 ||u - 1|| ||v - 1||`, because `uv - vu = (u-1)(v-1) - (v-1)(u-1)`. And the norm doesn't see conjugation: `||g y g^-1 - 1|| = ||y - 1||`.

**1.** For a representation put `a = max ||pi(y) - 1||` over `Y`. Then `||pi(u) - 1|| <= q a` for the elements `u, v` above, so `a <= m * 2 (q a)^2 = K a^2`. So `a = 0` or `a >= 1/K`. If `a = 0`, then `pi` is trivial on the normal closure of `Y`, which is `N`. This is part 1 with `d = 1/K`.

**2.** The function `a(t) = max ||pi_t(y) - 1||` is continuous, has values in `{0}` and `[1/K, 2]`, and `a(0) = 0`. So it is 0 everywhere.

**3.** Now let `U` be a tuple of unitary matrices with relator defect `D`, and `a = max ||y(U) - 1||`. For each `y` the expression from step 0, written in the generators and multiplied by `y^-1`, is a trivial word, so a product of at most `C_0` conjugates of relators, with `C_0` depending only on the presentation and the choices. So `a <= K a^2 + C_0 D`. If `a <= 1/(2K)`, then `K a^2 <= a/2`, so `a <= 2 C_0 D`. So `a` lies in `[0, 2 C_0 D]` or in `(1/(2K), 2]`. For `D < 1/(4 K C_0)` these two sets are separated, and a continuous path can't pass from one to the other. This is part 3 with `C = 2 C_0`, `r = 1/(2K)` and `d = 1/(4 K C_0)`. QED

Only finitely many relators are used. So a finitely generated group is enough in part 3, if the defect is counted on these relators.

**The remark about Voiculescu's theorem.** A separable quasidiagonal C*-algebra embeds in `prod M_(n_k) / sum M_(n_k)`. So a countable group with a faithful representation whose C*-algebra is quasidiagonal is MF. In `T` and `V`, which are simple, every nontrivial representation is faithful. In `F` every normal subgroup other than 1 contains `F'` (Cannon, Floyd, Parry 1996, Theorem 4.3, as quoted in arXiv:2610.25415: the proper quotients of `F` are abelian). So a representation that isn't trivial on `F'` is faithful.
