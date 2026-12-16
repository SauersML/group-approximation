---
rg: 2
id: higman-groups-on-five-or-more-generators-are-sofic-proof
kind: route
title: Baumslag--Solitar groups map to metabelian groups that split over the stable letter and kill the base
target: higman-groups-on-five-or-more-generators-are-sofic
requires:
  - long-cyclic-amalgams-are-sofic
---
Let `m`, `n` be nonzero integers and `G = < a, b | a b^m a^(-1) = b^n >`, `A = <a>`, `B = <b>`. We check the
hypotheses (H1) to (H4) of `long-cyclic-amalgams-are-sofic`.

Let `N = Z[1/(mn)]`, written additively, and `L = N x| <s>`, where `s` has infinite order and `s x s^(-1) = (n/m) x` for `x`
in `N`. This is an automorphism of `N`, as `m` and `n` are invertible in `Z[1/(mn)]`. `L` is metabelian, hence amenable.
Define `r : G -> L` by `r(a) = s`, `r(b) = 1` in `N`. The relation holds: `s` conjugates `m` to `(n/m) m = n`.
Let `rho : L -> A` send `N` to `1` and `s` to `a`.

* (H2) `r(b^j) = j` is nonzero for `j` nonzero, so `r` is injective on `B`; also `b` has infinite order in `G`.
* (H3) `rho(r(a)) = a`. (`a` has infinite order in `G`, because `s` has infinite order.)
* (H4) `rho(r(b)) = 1`.
* (H1) `G` is an HNN extension with vertex group `<b>` and stable letter `a`. The kernel of `r` meets every conjugate of
  `<b>` trivially, by (H2). So it acts freely on the Bass--Serre tree and is free. Free groups are residually solvable.

`A` and `B` are infinite cyclic. Take `k` such groups `G_i` with parameters `(m_i, n_i)` and generators `a_i`, `b_i`, and
let `phi_i(b_i) = a_(i+1)`. The cyclic amalgam is the group `Hig` of the target, so it is sofic for `k >= 5`.

For `H_k` take `(m_i, n_i) = (2, 1)`: the relation `a_i a_(i+1)^2 a_i^(-1) = a_(i+1)` is the same as
`a_i^(-1) a_(i+1) a_i = a_(i+1)^2`. For `Hbar_k(BS(1,m))` take `(m, 1)` in the same way.
