---
rg: 2
id: full-p-shift-over-rfrs-groups-is-direct-prime
kind: claim
title: Over free groups, surface groups, right-angled Artin groups and all other RFRS groups the full shift with n symbols is a product of two nontrivial subshifts only if n is composite
distinct_from:
  direct-factors-of-full-shifts-over-free-groups: that has the exact count for free groups, and a remark with a shorter proof of primeness for prime n over residually finite-p groups; this has the count along a tower for all RFRS groups.
  full-p-shift-over-hyperbolic-group-not-direct-prime: that gives torsion-free hyperbolic groups where the full p-shift does split; this gives a large class where it does not. Together they answer half of Meyerovitch's problem in both directions.
  free-group-shift-factors-count-like-full-shifts: that counts periodic points over all finite pictures of a free group; this counts only along one tower of subgroups, but for many more groups, and that is enough for primeness.
---
**ESTABLISHED** by [[full-p-shift-over-rfrs-groups-is-direct-prime-proof]].

**The printed problem.** T. Meyerovitch, *Direct topological factorization for topological flows*, https://arxiv.org/abs/1407.8343, proves for `Z^d` that the full shift with `n` symbols is direct prime (not a product of two nontrivial flows) if and only if `n` is prime
(Theorem 3.8), and that every direct factor of a full shift has as many periodic points of each kind as some full shift (Theorem 3.10). "Problem: Do Theorems 3.8 and 3.10 above extend to other countable groups?"

**Definition** (I. Agol, https://arxiv.org/abs/0707.4522). An infinite, finitely generated group `G` is RFRS (residually finite rationally solvable) if it has a tower `G = G_0 > G_1 > G_2 > ...` of normal subgroups of finite index with trivial intersection, such that each map
`G_i -> G_i/G_(i+1)` factors through `H_1(G_i; Z)` modulo torsion. So each step of the tower is seen by maps to `Z`.

**Theorem.** Let `G` be RFRS with such a tower, `A` a finite alphabet, and `A^G = X x X'` by a homeomorphism that commutes with `G`. Let `b` be the number of `G`-fixed points of `X`, and `b'` that of `X'`.

1. `b b' = |A|`, and for every `i` the number of points of `X` fixed by `G_i` is `b^[G:G_i]`, as for the full shift with `b` symbols.
2. `X` is a point if and only if `b = 1`.
3. So for `n >= 2` the full shift with `n` symbols over `G` is direct prime if and only if `n` is prime.
4. If the full shift with `n` symbols over `G` is a product of `k` nontrivial flows, then `k` is at most the number of prime factors of `n`, counted with multiplicity. (The product of the full shifts for the prime factors reaches this number. Whether every expansive flow is a finite
   product of direct prime flows is Question 2.1 of the paper.)

**Examples of RFRS groups.** Free groups of finite rank, closed orientable surface groups of genus at least one and right-angled Artin groups (T. Koberda and A. Suciu, https://arxiv.org/abs/1604.02010: by Proposition 1.1 they have the stronger property RFRp, see Section 2.1 there), their finitely generated infinite subgroups, and pure braid groups
(https://arxiv.org/abs/2608.13978).

**The other direction.** For every prime `p` there is a torsion-free hyperbolic group over which the full `p`-shift is not direct prime (`full-p-shift-over-hyperbolic-group-not-direct-prime`). So the answer to the problem depends on the group, also among torsion-free groups. In particular those
hyperbolic groups are not RFRS.

**Where the hypothesis is used.** Over `Z/4Z` the full shift with five symbols splits (Example 3.11 of the paper): there the map `Z/4 -> Z/2` does not lift to `Z`.

**Not answered here.** Whether direct factors over these groups are full shifts, and the count for subgroups outside the tower. For free groups the count holds for all subgroups of finite index (`free-group-shift-factors-count-like-full-shifts`).

**Credit.** For prime `n` and groups that are residually finite `p`-groups for `p = n`, which include the free, orientable surface and right-angled Artin groups above, there is a shorter proof that does not use the count: see the remark in `direct-factors-of-full-shifts-over-free-groups`, which is earlier than this page. What this page adds is the count in item 1, item 2 for every alphabet, item 4, and RFRS groups as a class. The count over `Z` is the case `d = 1` of Meyerovitch's Theorem 3.10 (over `Z` the use of periodic points goes back to G. Hansel, as reported there), and the induction on `d` in that paper is the model for our step from a group to the kernel of a map to `Z`. We found no earlier source for groups other than `Z^d`.

**Status.** Written and checked by AI only. No human has checked it.
