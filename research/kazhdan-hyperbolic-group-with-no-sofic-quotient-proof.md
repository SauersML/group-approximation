---
rg: 2
id: kazhdan-hyperbolic-group-with-no-sofic-quotient-proof
kind: route
title: "Make the sofic radical and a Kazhdan group surject onto one torsion-free hyperbolic quotient"
target: kazhdan-hyperbolic-group-with-no-sofic-quotient
requires:
  - torsion-free-nonsofic-hyperbolic-group
  - torsion-free-hyperbolic-kazhdan-partner-exists
  - olshanskii-g-subgroup-quotient-theorem
  - elek-szabo-sofic-permanence
---

Let `G` be the torsion-free nonsofic hyperbolic group of `torsion-free-nonsofic-hyperbolic-group`, and `T` a torsion-free non-elementary
hyperbolic group with property (T) (`torsion-free-hyperbolic-kazhdan-partner-exists`).

**The sofic radical.** Let `N` be the intersection of the kernels of all homomorphisms from `G` to sofic groups. `G` is countable, so `G/N` embeds
in a countable direct product of sofic groups, and it is sofic by `elek-szabo-sofic-permanence`. Since `G` is not sofic, `N` is nontrivial.

**N is non-elementary.** `G` is not sofic, so it is not virtually cyclic. A nontrivial normal subgroup of a torsion-free non-elementary hyperbolic
group is infinite. If it were virtually cyclic, `G` would preserve its two limit points and would be virtually cyclic.

**The quotient.** `P = G * T` is torsion-free, hyperbolic and non-elementary, and `N` and `T` are non-elementary subgroups. Finite subgroups of `P`
are trivial, so `E(P) = E(N) = E(T) = 1`, and both are `P`-subgroups in the sense of `olshanskii-g-subgroup-quotient-theorem`. By its second part
there is an epimorphism `f` from `P` onto a non-elementary hyperbolic group `Q` with `f(N) = f(T) = Q`. The same part says that `f` is a bijection on
conjugacy classes of elements of finite order, so `Q` is torsion-free. As a quotient of `T`, the group `Q` has property (T).

**No sofic quotient.** Let `s` be a homomorphism from `Q` to a sofic group. Then `s f` restricted to `G` kills `N`, by definition of `N`. So `s` is trivial
on `f(N) = Q`.
