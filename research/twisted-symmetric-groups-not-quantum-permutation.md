---
rg: 2
id: twisted-symmetric-groups-not-quantum-permutation
kind: claim
title: "Twisting S_n by a Klein four-group that is regular on four points gives a quantum permutation group exactly for n <= 6; for n >= 7 the twisted alternating group cannot act nontrivially on any finite set"
distinct_from:
  non-ce-quantum-automorphism-group-of-finite-graph-exists: "that page is about quantum permutation groups with a bad von Neumann algebra; here finite quantum groups that are not quantum permutation groups at all"
---

**The question.** Every finite group is a group of permutations (Cayley). A *quantum permutation group* is a closed quantum subgroup of Wang's `S_m^+` for some `m`; in algebra: a quotient Hopf algebra of `A_s(m) = C(S_m^+)`. T. Banica, J. Bichon and B. Collins, *Quantum permutation groups: a survey*, arXiv:math/0612724, end of the section "Cocycle twists of the symmetric group", ask as question (2): "Consider a finite quantum group G obtained as a twisting of S_n. Is it true that G is a quantum permutation group?" The answer is no.

**The twist.** Let `A = {1, (12)(34), (13)(24), (14)(23)}`, contained in `A_4 ⊂ A_n ⊂ S_n`. Let `σ` be a bicharacter on the character group `Â ≅ (Z/2)²` whose twisted group algebra is `M_2(C)`. Restriction of functions `C(S_n) -> C(A) = C[Â]` makes `σ` a Hopf 2-cocycle on `C(S_n)`. Write `C(S_n)^σ` for the twisted Hopf algebra: the same coalgebra with the product `[x][y] = Σ σ(x_1,y_1) σ^{-1}(x_3,y_3) [x_2 y_2]`. The same for `A_n` and for every finite group that contains `A`. In the dual language, which also works for infinite groups such as `Alt(N)` (the finitary alternating group of a countable set): the group algebra `C[G]` keeps its product and gets the coproduct `F Δ(·) F^*`, `F ∈ C[A]⊗C[A]`. For `A_n` and this `A` the twist is due to D. Nikshych, *K_0-rings and twisting of finite-dimensional semisimple Hopf algebras*, Comm. Algebra 26 (1998), 321–342 (cited here after Cuadra–Meir, arXiv:1804.01121).

**Theorem.** Let `n >= 4`.

1. `C(S_n)^σ` is a quotient of some `A_s(m)` if and only if `n <= 6`. For `n = 4` it is the function algebra of an ordinary group, for `n = 5, 6` it is a quotient of `A_s(6)`.
2. For `n >= 7` every action of the twisted `S_n` on a finite set, or on a probability space, factors through the sign `S_n -> Z/2`.
3. For `n >= 7` the twisted `A_n` has **no nontrivial action on any finite set and none on any probability space**. The same holds for the twist of the simple group `PSL_2(8)` by any of its Klein four-groups; this is a finite quantum group of dimension 504.
4. The twist of `Alt(N)` is an infinite discrete quantum group that is amenable, is an increasing union of finite quantum subgroups, has the hyperfinite II_1 factor as its von Neumann algebra, has no quotients except itself and 1, and has no nontrivial action on any probability space.

Among ordinary groups nothing of the kind exists: a finite group acts on itself, and every countable group acts faithfully on a probability space by its Bernoulli shift. So 3 and 4 are defects that belong to quantum groups alone. All these quantum groups are amenable and hyperlinear.

**The general principle.** Let `G` be a countable group, `p` a prime, `A ≅ (Z/p)²` a subgroup, `N` its normal closure, `σ` a bicharacter on `Â` with `C_σ[Â] ≅ M_p`. Suppose

- (H1) no homomorphism `N -> PU_p` is injective on `A`;
- (H2) every subgroup `S` of `G` that meets each conjugate of `A` nontrivially contains `A`.

Then in every action of the twisted `G` on a probability space `A` acts trivially, and the action comes from an action of the ordinary group `G/N`. Conversely, if `G` is finite and (H2) fails for `S`, the twisted `G` acts on the finite set `G/S`, and `A` acts nontrivially there. For `p = 2` both conditions hold as soon as `G` contains a copy of `A_7` in which `A` is the Klein four-group above, whatever the countable group `G` is (Lemma 4 in `sofic-discrete-quantum-groups-proof`).

**Why it is so, in three sentences.** Twisting back turns an action on a commutative algebra into an action of the ordinary group `G` on an algebra `E` that is commutative up to roots of unity governed by `A`. Such an `E` splits canonically into a part of the form `Z ⊗ M_p`, which gives (H1), and a commutative part, on which every point has a nontrivial stabiliser in every conjugate of `A`, which gives (H2). For `S_n` the second condition is a count: a permutation group that contains a double transposition on each four-element set contains a 3-cycle as soon as `n >= 7`; for `n = 6` the count is an equality, and `PGL_2(5)` realises it.

**What was known.** Banica, Bichon and Natale, *Finite quantum groups and quantum permutation groups*, arXiv:1104.1400, Theorem `s5` and Corollary `st-dual`, found the first finite quantum groups that are not quantum permutation groups, of dimension 24 = the least possible and 120, and showed that the class is not stable under twisting; the algebra twisted there is the dual of a Drinfeld double. The examples of dimension 24 and 120 are not twists of `C(S_4)` or `C(S_5)`: a twist keeps the coalgebra, so it has as many group-like elements as `S_n` has characters of degree 1, that is two, and these examples have at least 8 and 20. Their examples do act nontrivially on finite sets (the largest quantum permutation algebra inside the one of dimension 24 has dimension 8). Theorem `twist-abelian` of the same paper is the positive counterpart of (H1): twists of groups between `A` and `PU_p` are quantum permutation groups. J. Bichon (C. R. Acad. Sci. Paris 330 (2000)) twisted `C(S_n)` by subgroups generated by disjoint transpositions; those twists are quantum permutation groups on `n` points. Nikshych's twists of `A_n`, `n >= 5`, were the first nontrivial simple semisimple Hopf algebras; they have been studied for simplicity and for Hopf orders (arXiv:1804.01121), as far as we saw not for their actions. The twisted `A_5` acts on four points (Banica–Bichon, *Quantum groups acting on 4 points*, arXiv:math/0703118). We found no earlier answer to question (2) for a twist of `S_n` itself, and no earlier finite quantum group without any action on a finite set. Searched on 2026-12-16: this repository; the web for twists of symmetric groups and quantum permutation groups, trivial quantum permutation envelope, commutative coideal subalgebras of twisted Hopf algebras, actions of discrete quantum groups on classical spaces; the two papers and the survey named here were read in the source.

**How far it was checked.** One full review by an AI agent. A second AI agent compared the question with the printed text and read the proof for `n >= 7` once more (sections 1 to 3), without finding an error. No human expert has read it.

## Attempts

- **The least dimension** of a finite quantum group without any nontrivial action on a finite set is not known to us. The method gives 504. Among the simple groups of smaller order, twisted by `(Z/p)²`, none works: `A_5` (order 60) lies in `SO(3)`, so (H1) fails; for `PSL_2(7)` (order 168) the stabilisers of points and of lines of the Fano plane violate (H2) for the two classes of Klein four-groups; for `A_6` (order 360) and `p = 2` the two classes of subgroups `A_5` violate (H2); for `A_6` and `p = 3` the group lies in `PU_3`, so (H1) fails. Groups that are not simple, larger subgroups `A` and other constructions were not examined.
- **Other twists of `S_n`.** Only `A` regular on four points was treated. For a general abelian subgroup the splitting of `E` has more pieces, and we have no clean criterion.
- **Continuous actions on compact spaces.** The theorem speaks of von Neumann algebras `L^∞(X)`; no invariance of the measure is used. A version for `C(X)` without any measure was not written.
- **Check by machine.** The two actions on six points (`n = 5, 6`) were checked with exact arithmetic: the twisted product on `C^6` is commutative, and it is not for the action of the twisted `S_5` on the usual five points.
