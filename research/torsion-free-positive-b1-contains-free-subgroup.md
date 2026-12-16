---
rg: 2
id: torsion-free-positive-b1-contains-free-subgroup
kind: claim
title: Every torsion-free group with positive first L2-Betti number contains a nonabelian free subgroup
distinct_from:
  torsion-groups-have-every-first-l2-betti-number: that shows that with torsion the conclusion fails for every possible value; this asks about torsion-free groups.
  fp-positive-l2-betti-groups-are-acylindrically-hyperbolic: that is about finitely presented groups and a stronger conclusion; this has no finiteness assumption and assumes that there is no torsion.
---

**OPEN.** Let `G` be a torsion-free countable group with first L2-Betti number `β(G) > 0`. Does `G` contain a free subgroup on two generators?

**Known.**

- *Yes* for torsion-free groups that satisfy the strong Atiyah conjecture, and under the weaker condition (⋆) of Peterson and Thom (arXiv:0708.4327, Corollary 4.4).
- *No* for groups with torsion: Osin (arXiv:0812.2093) has torsion groups with `d` generators and `β ≥ d - 1 - ε`, and by `torsion-groups-have-every-first-l2-betti-number` every value in `[0, d - 1)` occurs.
- Osin's paper also has a torsion-free group without free subgroups, but it is made for another purpose (it is not unitarizable), and no positive `β` is claimed for it.

**It is a question about two generators.** If `G` is torsion-free and `β(G) > 0`, there are `a, b ∈ G` with `β(⟨a, b⟩) > 0`.

*Proof.* Suppose that `β(⟨a, b⟩) = 0` for all `a, b`. Fix `1 ≠ u ∈ G` and let `c : G -> ℓ²G` be a cocycle with `c(u) = 0`. For `g ∈ G` the cocycles on `A = ⟨u, g⟩` with values in `ℓ²G` that vanish at `u` have dimension `β(A) = 0`, because `u` has infinite order. So `c(g) = 0`, and hence `c = 0`. The cocycles of `G` that vanish at `u` have dimension `β(G)` (for groups that are not finitely generated see Peterson--Thom, Theorem 2.2), so `β(G) = 0`. ∎ This is close to Theorem 4.1 of Peterson and Thom.

So a counterexample exists if and only if there is a torsion-free group with two generators, `0 < β < 1`, and no nonabelian free subgroup (`β = 1` holds only for the free group on the two generators, by Step 7 of `torsion-groups-have-every-first-l2-betti-number-proof`).

**Searched on 2026-12-16:** this graph, arXiv titles, the public list of OpenAI's results, and the web, with one search restricted to arXiv and Zenodo. No answer was found.

## Attempts

- *Baire category cannot give a counterexample among limits of torsion-free hyperbolic groups.* Let `X` be the closure of the torsion-free hyperbolic groups in the space of groups with `d` marked generators. By upper semicontinuity (Pichot) the set `{β < 1/m}` is open in `X`. It is dense: a nonelementary torsion-free hyperbolic group is a limit of torsion-free common quotients with a hyperbolic group all of whose infinite quotients have `β = 0` (Olshanskii 1993 for common quotients that are injective on a given finite set; for the second group take a torsion-free uniform lattice in `Sp(n,1)`, `n ≥ 2`). The elementary groups in `X` have `β = 0` themselves. So `β = 0` for the generic group in `X`.
  This is where the approach breaks: the sets one wants to be generic, "no free subgroup" and "`β > 0`", are not generic together. What would revive it: a closed subspace of `X` on which `β` is bounded below and in which groups without free subgroups are still dense.
- *A counterexample is far from an Engel group.* Let `G` be torsion-free with `β(G) > 0`. For every `y ≠ 1` every generating set of `G` contains an `x` for which the repeated commutators `[x, y]`, `[[x, y], y]`, ... never reach `1` (`left-engel-elements-of-infinite-order-force-b1-zero`). This excludes one kind of group without free subgroups, not more: the proof needs relations that say that some element conjugates a known element to a known element. A general law does not say this.
- *Going on from the reduction.* A proof or a counterexample has to decide which relations in a torsion-free group with two generators can lower `β` by less than `1`. This was not pursued here.
