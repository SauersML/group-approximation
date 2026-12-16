---
rg: 2
id: open-manifold-with-aleph-1-smooth-structures
kind: claim
title: "Reported: in every dimension n ≥ 11 some simply connected open subset of R^n has exactly aleph_1 smooth structures up to diffeomorphism, so if the continuum hypothesis fails their number lies strictly between countable and the continuum (GPT-6.3 Astra, repository of Elliot Glazer)"
---
**Source.** GPT-6.3 Astra, *[An open manifold with exactly ℵ_1 smooth structures up to diffeomorphism](https://github.com/elliotglazer/astra-6-3-math/tree/smoothings-and-vaught-v1.3.0/smoothings-and-vaught)*, in the repository of Elliot Glazer, `github.com/elliotglazer/astra-6-3-math`, tag `smoothings-and-vaught-v1.3.0`, 15 December 2026.

**Status.** Reported, not refereed. By its own account the paper is AI-generated and was checked only by its author, that is, by the system that wrote it; it claims no independent review. Lean covers only the input from logic, the infinitary sentence with `ℵ_1` countable models: that proof is by Ackerman, Freer and Knight. Nothing about manifolds is formalized. We did not run Lean.

**What we checked** (16 December 2026). We read the introduction, the theorems with their definitions, the statement of scope, the release record and the description of the Lean file, all at the tag, and the question on MathOverflow. We did not check the proof.

**The question.** *Must the number of smooth structures be countable or continuum?*, [MathOverflow 474243](https://mathoverflow.net/questions/474243), 1 July 2024, for connected manifolds without boundary.

## Statement

The theory is `ZFC`. Manifolds are Hausdorff and second countable, without boundary. `St(M)` is the set of smooth structures on the topological manifold `M`, where two count as the same if some homeomorphism of `M`, no matter which, is a diffeomorphism between them.

1. For every `n ≥ 11` there is a simply connected open set `M ⊂ ℝ^n` with `|St(M)| = ℵ_1`.
2. More generally, let `A` be a countable structure in a countable finitary language with a distinguished linearly ordered sort `I`, and let `G` be the group of permutations of `I` that come from automorphisms of `A`. For every `n ≥ 11` there is a simply connected open `M ⊂ ℝ^n` with a bijection between `St(M)` and the `G`-orbits of final segments of `I`. The empty segment and all of `I` count as final segments.
3. For the manifold constructed for point 1 there is no nonempty perfect set of pairwise different smooth structures, in the natural Polish space of codes for atlases. This holds under the continuum hypothesis too. Then every real-valued Borel invariant of the smooth structure takes only countably many values.
4. For every `n ≥ 11`, the numbers `|St(M)|` for simply connected open `M ⊂ ℝ^n` are exactly `1, 2, 3, …, ℵ_0, ℵ_1, 2^{ℵ_0}`. For every manifold without boundary `ℵ_1` is the only possible value strictly between `ℵ_0` and `2^{ℵ_0}`.

The paper does not claim that 11 is the least dimension. It shows that for `n ≤ 4` no nonempty connected open subset of `ℝ^n` has uncountably many smooth structures without a perfect set of different ones. So the least dimension for this, among simply connected open subsets of `ℝ^n`, lies between 5 and 11.

**The size of the continuum.** If the continuum hypothesis fails, point 1 answers the question with no. If it holds, `ℵ_1` is the continuum, and only point 3 says something.

## How it hangs together with our pages

The second Pontryagin class of a smoothing is a linear functional on `H_7(M)`, a direct sum of groups of order 7. It vanishes on an initial part of the order `I` and not beyond, and the orbit of this cut is the whole invariant. A tree built from a counterexample to Vaught's conjecture for infinitary logic turns countable models into cuts; the paper adapts the method of Conant, Freitag, Harrison-Trainor and Terry, whose main theorem is in `first-order-vaught-conjecture-is-false`.

For complex structures the answer is the opposite: `complex-structures-number-aleph-1-iff-ch`.
