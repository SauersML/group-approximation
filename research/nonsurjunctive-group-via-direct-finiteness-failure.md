---
rg: 2
id: nonsurjunctive-group-via-direct-finiteness-failure
kind: route
title: A one-sided inverse in F_p[G] gives a linear automaton over p symbols that is injective and not surjective
target: some-group-is-not-surjunctive
requires:
  - direct-finiteness-fails-in-every-positive-char
  - stable-finiteness-failure-refutes-surjunctivity
---
Fix a prime `p`. The first premise (Mghirbi–Douglas; for `p = 2` the group and `a, b` are OpenAI's) gives a group `G` and `a, b` in `F_p[G]` with
`ab = 1` and `ba != 1`. The second premise with `k = F_p`, `n = 1`, `B = a`, `A = b` says that `G` is not surjunctive.
Elek and Szabó observed this implication (*Sofic groups and direct finiteness*, J. Algebra 280 (2004), 426–434, Section 1).

**The automaton, written out.** For `c` in `F_p[G]` and `x : G -> F_p` put `(T_c x)(g) = sum_h c(h) x(gh)`, a finite sum.

1. `T_c` is given by a local rule on the support of `c` and commutes with left translation. So it is a cellular automaton.
2. `(T_c T_d x)(g) = sum_(h,k) c(h) d(k) x(ghk)`, so `T_c T_d = T_(cd)`.
3. `(T_c 1_{k})(1) = c(k)` for the indicator function of `k`. So `T_c = T_d` only if `c = d`.
4. `T_a T_b = T_1` is the identity, so `T_b` is injective.
5. If `T_b` were surjective, it would be a bijection with inverse `T_a`, and `T_(ba) = T_b T_a` would be the identity.
   Then `ba = 1` by 3, which is false.

So `T_b` is injective and not surjective on `F_p^G`. The groups `G` can be taken finitely presented, torsion-free and
hyperbolic, and every prime alphabet size occurs.
