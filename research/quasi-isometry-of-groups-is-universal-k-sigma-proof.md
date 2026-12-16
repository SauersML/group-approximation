---
rg: 2
id: quasi-isometry-of-groups-is-universal-k-sigma-proof
kind: route
title: "Write the sequence into the twist of a small cancellation group, and let the dictionary turn it into a shape"
target: quasi-isometry-of-groups-is-universal-k-sigma
requires:
  - central-extensions-qi-iff-classes-agree-up-to-scale
---

*The theorem is due to M. Lupini, https://doi.org/10.5281/zenodo.24614278 (28 November 2026), Theorem A and Corollary B(1). This is a second proof, found later and without knowledge of that paper. The group `K`, the twists and the claim below have close counterparts in section 3 there; the groups `G_x` are different. The claim page compares the two.*

**Input.** (T) S. Thomas, Groups Geom. Dyn. 2 (2008), Theorem 3.2: quasi-isometry on the space of marked finitely generated groups is K-sigma. (R) C. Rosendal, *Cofinal families of Borel equivalence relations and quasiorders*, J. Symb. Logic 70 (2005): the relation `x E y` if and only if `sup |x(n) - y(n)| < infinity`, on the sequences with `1 <= x(n) <= n`, is a universal K-sigma equivalence relation (Definition 18 and Proposition 19 there, with coordinates from 0 to `n-1`; Definition 4.1 and Theorem 4.2 in the paper of Thomas). (L) Lyndon: the presentation complex of a `C'(1/6)` presentation without proper powers is aspherical. (G) Greendlinger's lemma: in a `C'(mu)` presentation, `mu <= 1/6`, a nonempty cyclically reduced word that is 1 in the group contains, as a cyclic word, a subword `s` of a cyclic conjugate `r` of a relator or its inverse with `|s| > (1 - 3 mu)|r|`. For (L) and (G) see Lyndon and Schupp, *Combinatorial Group Theory*, chapters III and V.

**The group K.** Let `K = <a, b | r_1, r_2, ...>` with

`r_n = a b^(100n+1) a b^(100n+2) ... a b^(100n+100)`,  `L_n := |r_n| = 10000 n + 5150`.

A full block `a b^i a` occurs in only one relator and at one place in it. So a piece (a common beginning of two different cyclic conjugates of relators or their inverses) contains no full block; it is part of some `b^i a b^j` with `i, j <= 100n+100`, or of the inverse of such a word, and has length at most `200n + 201 < L_n / 37`. So the presentation satisfies `C'(1/37)`. No relator is a proper power. `K` is torsion-free.

**The twists.** For a sequence `z` of integers let `K_z = <a, b, t | t central, r_n = t^(z(n)) for all n>`. *The element `t` has infinite order in `K_z`.* Let `F` be the free group on `a, b` and `R` the normal closure of the relators. By (L) the relation module `R/[R,R]` is a free `Z[K]`-module on the `r_n`, so `R/[F,R]` is the free abelian group on the `r_n`. `K_z` is the quotient of `F/[F,R] x <t>` by the central elements `r_n t^(-z(n))`, and these generate a direct complement of `<t>` in `R/[F,R] x <t>`. So `<t>` embeds. So `K_z` is a central extension of `K` by `Z`. Let `c_z` be its class and `h_z(w)` the twist of a loop `w`, with the lifts `a, b`. Then `h_z(r_n) = z(n)`.

**Claim.** `c_z ~ c_(z')` if and only if there is a real `lambda != 0` such that the numbers `(z'(n) - lambda z(n)) / L_n` are bounded.

If `c_z ~ c_(z')`, use the loops `r_n`. For the converse let `B` be a bound for these numbers, and put `h = h_(z') - lambda h_z`. This is additive on loops, does not change under conjugation and free reduction, and `h(r_n) = z'(n) - lambda z(n)`. We show `|h(w)| <= 2B|w|` for each loop `w`, by induction on the length. We may assume that `w` is cyclically reduced and not empty. By (G) with `mu = 1/37`, after a cyclic permutation `w = s v`, where `s q` is a cyclic conjugate of some `r_n` or its inverse and `|s| > (34/37) L_n`, `|q| < (3/37) L_n`. Then `w' = q^(-1) v` is a loop with `|w'| < |w| - (31/37) L_n`, and `h(w) = h(w') + h(sq)`, `|h(sq)| <= B L_n`. So `|h(w)| <= 2B|w'| + B L_n <= 2B|w|`.

**The reduction.** For `x` with `1 <= x(n) <= n` define a sequence `xi_x` by `xi_x(2i) = i` and `xi_x(2i-1) = x(i)`, `i >= 1`, and put `z_x(n) = L_n xi_x(n)`. Let `G` and `rho : G -> K` be as in `central-extensions-qi-iff-classes-agree-up-to-scale` for this `K`, and `G_x = rho^*K_(z_x)`. By the theorem on that page and the claim, `G_x` and `G_y` are quasi-isometric if and only if

there is a real `lambda != 0` such that `xi_y(n) - lambda xi_x(n)` is bounded.

For even `n = 2i` the difference is `(1 - lambda) i`. So `lambda = 1`, and the condition says that `x(i) - y(i)` is bounded. So `G_x` and `G_y` are quasi-isometric if and only if `x E y`.

`G` is torsion-free, because `K` is, and so are the `G_x`.

**Continuity.** `K` is not commutative, since by (G) no word as short as `[a,b]` is 1 in it. So the theorem is used for `K` itself, and its proof does not replace `K` by `K x F_2`. Mark `G_x` by the lifts of a fixed generating set of `G` (`a, b` for `K`, and the lifts of generators of `P` and `Q` on which the extension is trivial) and by `t`. A word `v` in these generators is 1 in `G_x` if and only if its image `w` in `G` is 1 and the exponent sum of `t` in `v` plus `h(rho(w))` is 0, where `h` is the twist for `z_x`. The number `h(rho(w))` is an integral combination of finitely many `z_x(n)`, and which ones, with which coefficients, does not depend on `x`: write `rho(w)` in `F` as a product of conjugates of relators. So `x -> G_x` is a continuous map to the space of marked groups. By (T) and (R) quasi-isometry is a universal K-sigma equivalence relation. QED

**The consequences.** (Numbers 1, 2 and 4 are also in Lupini's papers, see the claim page.) 1. Virtual isomorphism of finitely generated groups is K-sigma and not universal (Theorem 1.11 of the paper of Thomas), so it reduces to quasi-isometry, and quasi-isometry does not reduce to it. 2. `E_1` is K-sigma, so it reduces to quasi-isometry; by A. Kechris and A. Louveau, J. Amer. Math. Soc. 10 (1997), it does not reduce to an orbit relation of a Polish group. Isomorphism of countable structures, isometry of separable complete metric spaces (S. Gao and A. Kechris), homeomorphism of compact metric spaces, and isomorphism of separable C*-algebras (G. Elliott, I. Farah, V. Paulsen, C. Rosendal, A. Toms and A. Tornquist) reduce to orbit relations. 3. By Rosendal, Theorem 24, bi-Lipschitz equivalence of compact metric spaces is Borel bireducible with the universal K-sigma relation; so it reduces to quasi-isometry of groups by the theorem. 4. `G_x` contains free subgroups, so it is not amenable, and a quasi-isometry between such groups is at finite distance from a bi-Lipschitz bijection (Whyte). Bi-Lipschitz equivalence is K-sigma for the same reason as quasi-isometry: for a fixed constant the condition is closed, by a selection argument on balls.
