---
rg: 2
id: return-sets-of-one-fixed-map-can-be-undecidable
kind: claim
title: "For one fixed polynomial map of affine space and one fixed subvariety, no algorithm decides whether the images of the subvariety ever meet a given closed subset (Bell)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Jason Bell, [*An undecidable problem in dynamics*](https://arxiv.org/abs/2610.22123), arXiv 2610.22123v1, 15 October 2026, Theorems 1.2 and 1.3.

**Statement.** 1. There are a quadratic birational endomorphism `f` of the affine space of dimension 17 over `Q` and a closed subvariety `Z`, both fixed, such that no algorithm decides, from the equations over `Q` of a closed subset `V`, whether the set of all `n` with `f^n(Z) ∩ V ≠ ∅` is empty.
2. There are a quadratic birational endomorphism `f` of `A^3` over `Q` and smooth closed curves `Z` and `V`, both isomorphic to `A^1`, such that `Tor_1((f^n)^* O_V, O_Z)` is nonzero exactly when `n` is a square `r^2` with `r ≥ 1`.

**The question it answers.** Part 2 refutes the case of endomorphisms of a conjecture of Bell, Satriano and Sierra. The construction extends an example of Lee and Nam. For a single point in place of `Z` the dynamical Mordell–Lang conjecture predicts sets that are eventually periodic; for automorphisms the conjecture of Bell, Satriano and Sierra is not touched.

**What it gives us.** In part 1 no computable function that is defined for all `V`, given by equations, bounds the least `n` with `f^n(Z) ∩ V ≠ ∅`, when there is one: for a given `n` the paper notes that the condition can be decided, so a bound would decide emptiness by trying all `n` up to it.
