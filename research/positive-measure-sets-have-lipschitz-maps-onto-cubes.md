---
rg: 2
id: positive-measure-sets-have-lipschitz-maps-onto-cubes
kind: claim
title: "Every measurable subset of R^d of positive Lebesgue measure has a Lipschitz map onto a cube (Gáspár)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Attila Gáspár, [*Solution of Laczkovich's Lipschitz mapping problem*](https://arxiv.org/abs/2610.38834), arXiv 2610.38834v2, 18 November 2026, Theorems 1.4, 1.11 and 1.12 and Corollary 1.14.

**Statement.** 1. For every measurable `A ⊆ R^d` of positive measure there is a 1-Lipschitz map `f: R^d → R^d` such that `f(A)` has nonempty interior.
2. Let `C` be a compact subset of positive measure of the ball of radius `M` around 0, and let `R` be the radius of a ball whose volume is that of the ball of radius `M` without `C`. Then `C` has a 1-Lipschitz map onto the ball of radius `M - R` around 0.
3. For every `d` there is a constant `c > 0` such that every measurable set of measure 1 in `R^d` has a 1-Lipschitz map onto the cube `[0, c]^d`.
4. For every Jordan measurable `A ⊆ R^d` and every `ε > 0` there is a 1-Lipschitz map `f: R^d → R^d` such that `f(A)` has measure at least that of `A` minus `ε` and is a polyhedron, in the sense that finitely many hyperplanes cover its boundary.

**The question it answers.** A question of Laczkovich (1991). In the plane it was answered by Preiss, and part 3 is due to Matoušek there. Part 4 answers a question of Kolmogorov for Jordan measurable sets; for measurable sets in general the answer is no (Balka, Elekes and Máthé).

**What it gives us.** Part 1 gives the title in one line: compose `f` with the nearest-point projection of `R^d` onto a cube contained in `f(A)`, which is 1-Lipschitz and fixes the cube.
