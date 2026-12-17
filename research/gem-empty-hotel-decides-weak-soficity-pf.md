---
rg: 2
id: gem-empty-hotel-decides-weak-soficity-pf
kind: route
title: Forget the light and keep only the places, and use that nilpotent kernels do no harm
target: gem-empty-hotel-decides-weak-soficity
requires: [residually-solvable-by-weakly-sofic-is-weakly-sofic]
---

Let `Lambda` be the set of all lamps. A state is a pair `(S, e)` with `S` a finite subset of `Lambda` and `e = +-1`. For a permutation `q` of `Lambda`, a finite set `D` of lamps, a set `J` of lamps and a sign `a` define

    [D, J, a, q] (S, e) = ( q(S) + D,  e a (-1)^|q(S) n J| ),

where `+` is the symmetric difference. We write `0` for the empty set. These maps are permutations of the states, and they form a group. The composition (first the right one, then the left one) is

    [D, J, a, q] [D', J', a', q'] = [D + q(D'), J + q(J'), a a' (-1)^|q(D') n J|, q q'],

because `|(A + q(D')) n J|` and `|A n J| + |q(D') n J|` have the same parity for every finite set `A`, and `|q'(S) n J'| = |q q'(S) n q(J')|`. Only parities of finite sets occur, so `J` may be infinite. The map `[D, J, a, q] -> q` is well defined, because `q` is determined by how the map changes the
number and the places of the lit lamps: `[D, J, a, q]` sends `S` and the empty set to sets that differ by `q(S)`. It is a homomorphism `r` to the permutations of `Lambda`.

**All eleven moves are of this form.** The eight generators of `Q` are `[0, 0, 1, q]`. The switch is `x = [{one lamp}, 0, 1, 1]`. The checks `z` and `z_+` are `[0, J, 1, 1]`, with `J` the set of all lamps in `T`, or in the rooms `k >= 0`. So `G` is a group of such maps.

**The kernel.** Let `K` be the kernel of `r` on `G`. It contains `x`, `z`, `z_+`, and `c = [0, 0, -1, 1]`. For two elements with `q = q' = 1` this gives

    [D, J, a, 1] [D', J', a', 1] = [D + D', J + J', a a' (-1)^|D' n J|, 1].

So any two elements of `K` commute up to `c`, and `c` commutes with everything. So `K` is nilpotent of class at most 2. The class is 2, because `z_0` and `x_0` lie in `K` and do not commute.

**The complement.** The maps `[0, 0, 1, q]` form a group that `r` maps injectively to the permutations of `Lambda`. `Q` lies in it, so `Q n K = 1`. The eleven generators of `G` lie in `K` or in `Q`, and `K` is normal, so `G = K Q`. So `G` is the semidirect product of `K` and `Q`.

**Weak soficity.** If `G` is weakly sofic, so is its subgroup `Q`. If `Q` is weakly sofic, then `G` is an extension of the weakly sofic group `G/K = Q` by the solvable group `K`, so it is weakly sofic by `residually-solvable-by-weakly-sofic-is-weakly-sofic`. []
