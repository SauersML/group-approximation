---
rg: 2
id: first-l2-betti-numbers-of-simple-groups-are-dense
kind: claim
title: For every d at least 2, the first L2-Betti numbers of infinite simple torsion groups with d generators are dense in [0, d-1]
distinct_from:
  torsion-groups-have-every-first-l2-betti-number: that prescribes the value exactly for torsion groups that are not known to be simple; this gives simple groups, with the value up to an arbitrarily small error.
  fp-simple-group-with-positive-first-l2-betti-number: that asks for a finitely presented simple group; the groups here are finitely generated and not finitely presented.
---

Write `β(G)` for the first L2-Betti number of a countable group `G`.

**Theorem.** Let `d ≥ 2`, `0 ≤ x ≤ d - 1` and `ε > 0`. There is an infinite simple torsion group `T` with `d` generators and `|β(T) - x| < ε`. It can be chosen as a direct limit of surjections between hyperbolic groups.

**Corollary.** The first L2-Betti numbers of finitely generated infinite simple groups are dense in `[0, ∞)`.

**What it says.** For a group with `d` generators `β` lies between `0` and `d - 1`. Simplicity excludes no open interval of this range. For torsion-free simple groups one expects something very different: Osin and Thom conjectured `β(G) ≤ n - 1` for torsion-free groups `G` that are the normal closure of `n` elements. This would give `β = 0` for simple ones. The conjecture is false for groups that are not finitely generated (arXiv:2608.25988).

**The new point in the proof.** To compare `β(K/⟨⟨h^n⟩⟩)` with `β(K)` from below one usually needs that the quotients are residually finite, or that `K` itself is virtually locally indicable (Petrosyan and Sun, arXiv:2412.16090, Theorem 1.2). In an infinite construction one of these must hold at every stage. The filling theorems that we know ensure this only if the relators lie in subgroups of finite index that the theorem chooses. We could not make the limit simple with such relators, because finite quotients survive. Here only a subgroup `B` of the hyperbolic group `K` has to be residually finite. For the whole group an inequality is enough that counts Euler characteristics:

    β(K) ≥ β(B) + χ(B) - χ(K).

This holds under a homological condition on `(K, B)` that the construction preserves. If `h` is not conjugate into `B` and generates its own maximal virtually cyclic subgroup, the relation `h^n = 1` lowers the right side by at most `1/n`, for every large `n`. So `n` can be chosen prime to the orders of the generators, and this makes the limit simple.

**What was known.** Osin and Thom (arXiv:1108.2411): for every `ε > 0` there is an infinite simple group with `d` generators and `β ≥ d - 1 - ε`. The steps that make the limit simple follow them. In arXiv:2601.00074 simple groups with property (T) and prescribed second L2-Betti number are constructed. L2-Betti numbers of fillings are studied by Petrosyan and Sun (arXiv:2412.16090). Searched on 2026-12-16: this graph, the web, arXiv and Zenodo, by topic. We found no earlier statement of the theorem. This is not a priority claim.

**Not decided here.** Whether every number in `[0, d-1)` occurs exactly. Whether a finitely generated torsion-free simple group can have `β > 0`.

Route: `first-l2-betti-numbers-of-simple-groups-are-dense-proof`.

## Attempts

**The exact value.** We tried to repeat the construction of `torsion-groups-have-every-first-l2-betti-number`, where the value is corrected at every stage.

*Where it breaks.* One has to know that a relation `h^n = 1` lowers `β` by little. In the present proof this is known for the right side of the inequality above, but not for `β` itself. The difference of the two sides may grow a little at each stage, and nothing excludes that `β` later falls by the whole difference at once.

*What would revive it.* A hyperbolic group that acts properly and cocompactly on a CAT(0) cube complex should keep this property after adding `h^n = 1`, for every large `n`. For torsion-free groups this follows from Theorem 3.5 of Futer and Wise (arXiv:2106.04497). They list the generalization of their main theorem to groups with torsion as an open problem, and say that cubical small cancellation theory has not been described for groups with torsion. With such a result for all large `n` the quotients would be residually finite, and the argument for torsion groups would give the exact value. It would also give the missing lower bound if `K/⟨⟨h^n⟩⟩` stayed virtually locally indicable for every large `n`, by the theorem of Petrosyan and Sun quoted above.
