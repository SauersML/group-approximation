---
rg: 2
id: nilpotent-cocycle-linear-first-layer-lifts
kind: claim
title: If the first layer of an integrable cocycle between nilpotent groups is linear up to a coboundary, and the commutator subgroup of the target has class at most 2, then the linear map comes from a homomorphism
---
**In plain words.** A map between two nilpotent groups that respects distances need not respect the multiplication. But suppose that its coarsest part, the part modulo commutators, is linear up to an error that is bounded in the mean. If the commutator subgroup of the target has class at most 2, then one can average the finer parts over all places of the group, and the averages, after one correction, form a true homomorphism.

**Setting.** `G` and `H` are simply connected nilpotent Lie groups, `N = [H,H]`, `H/N = V_1` (a vector space), and `h -> h_1` is the projection `H -> V_1`. `(O,mu)` is a standard probability space with a measurable right action of `G` that preserves `mu` and is ergodic. A *cocycle* is a measurable map `c : O x G -> H` with `c(o,gh) = c(o,g) c(og,h)` for all `g, h` and almost all `o`. We assume that `g -> log c(.,g)` is a continuous map from `G` to `L^p(O,mu)` for every finite `p`.

**Theorem.** Let `L : G -> V_1` be a continuous homomorphism, and let `x : O -> V_1` be a function that is in `L^p(mu)` for every finite `p`, such that for every `g`

(*) `c(o,g)_1 = L(g) + x(og) - x(o)` for almost all `o`.

If `N` is nilpotent of class at most 2, then there is a continuous homomorphism `phi : G -> H` with `phi(g)_1 = L(g)`.

If in addition `dim G = dim H` and `L` is onto, then `phi` is an isomorphism.

**When does the condition on `N` hold?** If `H` has class at most 5, since `[N,[N,N]]` lies in the sixth term of the lower central series. Also if `H` is metabelian, of any class.

**Use.** A Lipschitz quasi-isometry `f : G -> H` gives such a cocycle on the closure of its translates, with an ergodic invariant measure: `c(F,g) = F(g)`. Then (*) says that `f` is linear in the first layer, up to an error that is bounded in the mean. This is used in `rigid-cone-nilpotent-groups-qi-iff-isomorphic`.

**Relation to earlier results.** Averages over an amenable group turn quasi-isometries into maps in cohomology. In this way Y. Shalom (Acta Math. 192 (2004), 119-185) gets the Betti numbers and R. Sauer (https://arxiv.org/abs/math/0312129v2) the real cohomology ring; see also T. Gotfredsen and D. Kyed (https://arxiv.org/abs/1904.03862) and G. Antonelli and R. Young (https://arxiv.org/abs/2405.18598). They do not need assumption (*). M. Mukherjee, S. Samanta and S. Thandar (https://arxiv.org/abs/2610.13055v1, Proposition 5.9 and Corollary 6.4) study quasi-isometries whose first layer is linear up to a bounded error, and get an isomorphism of the cohomology rings that is the transpose of the linear map in degree one. With (*) we get the group itself, if `N` has class at most 2. The cohomology ring alone does not determine the group (M. Amann, https://arxiv.org/abs/1710.04542). We found no earlier proof of the theorem in a web search (16 December 2026).

**What is open.** The case that `N` has class 3 or more. The step that breaks is named in the route.
