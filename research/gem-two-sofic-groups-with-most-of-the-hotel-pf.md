---
rg: 2
id: gem-two-sofic-groups-with-most-of-the-hotel-pf
kind: route
title: Glue amenable pieces, one for the mirror, one for each mover and one for the switches, along amenable subgroups
target: gem-two-sofic-groups-with-most-of-the-hotel
requires: [elek-szabo-amalgams-over-amenable-subgroups-are-sofic]
---
Notation as in the target. The review is `research-reviews/gem-two-sofic-groups-with-most-of-the-hotel.md`.

Everything is glued to `D = <c> x ((A x sigma A sigma) semidirect <sigma>)`, which is amenable.

*Movers.* Let `Q_k` be the subgroup `<c> x sigma A sigma x A_k` of `D` for group 1, and `<c> x sigma A sigma x A` for group 2. It has an automorphism of order 2
that exchanges `sigma b sigma` and `b_k` for all `b` in `A`, and fixes `c` and, for group 2, all `A_j` with `j != k`. Let `R_k` be the semidirect product
of `Q_k` with this automorphism, which we call `p_k`.

*Switches.* Let `W` be the semidirect product of `<c> x A` with a group `(Z/2)^4` whose generators `x_a` act by `b -> c^(f_a(b)) b`. Here `f_a : A -> Z/2` is a
homomorphism: for group 1 the coordinate of `u_a` modulo 2, for group 2 one that is 0 on all `A_j`, `j != a`, and 1 on `z_a`. These automorphisms have
order 2 and commute with each other. In group 1, `x_a` commutes with all `A_k`, `k >= 1`, since `f_a(b^(2^k)) = 0`.

*Glueing.* The group is `D`, glued to each `R_k` along `Q_k` and to `W` along `<c> x A`. All pieces are amenable, hence sofic, and so are the subgroups along
which we glue. By `elek-szabo-amalgams-over-amenable-subgroups-are-sofic`, used once for each piece, each finite stage is sofic, and so is the union
of the stages. In an amalgam the pieces are embedded, so `c != 1` and `A` is embedded. And `c` is central in every piece, hence in the group.
