---
rg: 2
id: critical-densities-obey-a-maximum-law-proof
kind: route
title: Random groups are perfect at every positive density
target: critical-densities-obey-a-maximum-law
requires:
  - words-that-normally-generate-random-groups
---

**Random groups are perfect.** Let `d > 0`. The group `F/[F,F]` is amenable, so `η([F,F]) = 1`. By Theorem 1 of the prerequisite, `[F,F]` maps onto `Q_d` with probability tending to `1`. So `Q_d = [Q_d, Q_d]`.

**The law.** Since `[N_1, N_2] ⊆ N_1 ∩ N_2 ⊆ N_i`, we have `c*([N_1,N_2]) >= c*(N_1 ∩ N_2) >= max( c*(N_1), c*(N_2) )`. Conversely let `d` be larger than the maximum. Then `d > 0`, and with probability tending to `1` both `N_1` and `N_2` map onto `Q_d`, and `Q_d` is perfect. Then the image of `[N_1, N_2]` is `[Q_d, Q_d] = Q_d`. So `c*([N_1,N_2]) <= d`.

**Quotients.** `F/(N_1 ∩ N_2)` is the image of `F` in `F/N_1 × F/N_2`, and `F/N` dies under the relations exactly when `N` maps onto `Q_d`. If `Q_d` is perfect and both `N_i` map onto it, so does `[N_1, N_2]`; and if `N_1 ∩ N_2` maps onto it, so do both. For the series take `N_1 = N` and for `N_2` the preceding term, and `N_1 = N_2` for the derived series, and use induction.

**Brunnian words.** Let `M >= 3`. By Theorems 1 and 2 of the prerequisite and its formula, `c*(N_i) = c(N_i) = 1 - η(N_i)`, the same number for all `i`. By the law `c*(B) = c(N_1)`. It remains to see that `η(B) < η(N_1)`. The group `N_1/(N_1 ∩ N_2)` is isomorphic to the image of `N_1` in `F/N_2`, which is the normal closure of a free generator in a free group of rank
`M - 1 >= 2`. This is a free group that is not cyclic, so it is not amenable. By Kesten, *Symmetric random walks on groups*, Trans. AMS 92 (1959) 336--354, Theorem 2, the spectral radius of `F/(N_1 ∩ N_2)` is strictly smaller than that of `F/N_1`. By Grigorchuk's formula `2Mρ = q^η + q^(1-η)`, in which the right side increases with `η >= 1/2`, `η(N_1 ∩ N_2) < η(N_1)`. And
`B ⊆ N_1 ∩ N_2`.

**Same Cayley graph.** Let `F = F_10`, and let `Σ = F/N_Σ` be the group of Rattaggi, https://arxiv.org/abs/math/0411546, with generators `a_1, ..., a_6, b_1, ..., b_4`. Its relators have length 4, and it acts freely and transitively on the vertices of `T_12 × T_8`. This complex is contractible, so `Σ` is torsion-free, and the Cayley graph of `Σ` is the 1-skeleton of `T_12 × T_8`. The same holds for
`F_6 × F_4 = F/N_×`. A reduced word is trivial in the group exactly when its path in the Cayley graph is closed, and the reduced words correspond to the paths without backtracking. So `N_Σ` and `N_×` have the same number of reduced words of each length. The spectral radius `ρ` of the simple random walk satisfies `20ρ = 2 sqrt(11) + 2 sqrt(7)`, and Grigorchuk's formula gives `1 - η = 0.2170`.
- *`Σ` dies at every `d > 0`.* By Theorem 3.5 there, `Σ` has a simple normal subgroup `Σ_0` of index 4. All relators of `Σ` have even length, so a random relator `r`, of odd length, is not trivial in `Σ`. Its normal closure in `Σ` is an infinite normal subgroup, because `Σ` is torsion-free. So it meets `Σ_0` in a nontrivial normal subgroup of `Σ_0`, and contains `Σ_0`. So `Σ/⟨⟨R⟩⟩` is a
  quotient of the abelian group `Σ/Σ_0` of order 4, and also of `Q_d`, which is perfect with probability tending to `1`. So it is trivial, and `c*(N_Σ) = 0`.
- *`F_6 × F_4` dies at `0.1239`.* `N_×` is the intersection of the normal closure of the six generators `a_i` and that of the four generators `b_j`. By the formula of the prerequisite with `M = 10`, their critical densities are `0.0560` and `0.1239`. By the law `c*(N_×) = 0.1239`.

**The filter.** Let `d > 0`. Closure under intersections is the law, closure upwards is clear. All these subgroups are normal, so they are a basis of neighbourhoods of `1` for a group topology. If `N` is open, then `N` contains one of them, so `c*(N) < d`, and then the image of `F/N` under the relations is trivial with probability tending to `1`.
