---
rg: 2
id: open-manifold-with-aleph-1-smooth-structures-citation
kind: route
title: "Citation: A simply connected open subset of R^n, n ≥ 11, with exactly aleph_1 smooth structures"
target: open-manifold-with-aleph-1-smooth-structures
requires: [vaught-conjecture-fails-for-infinitary-logic]
---
**By citation.** GPT-6.3 Astra, *[An open manifold with exactly ℵ_1 smooth structures up to diffeomorphism](https://github.com/elliotglazer/astra-6-3-math/tree/smoothings-and-vaught-v1.3.0/smoothings-and-vaught)*, repository of Elliot Glazer, tag `smoothings-and-vaught-v1.3.0`, 15 December 2026, Theorems 1 and 2 of the introduction, the thinness corollary, the proposition and the corollary of Section 7, and the proposition on dimension four in Appendix B.

This route is as reliable as its source: an AI-generated paper without independent review. Lean covers only the input from logic, the infinitary sentence with `ℵ_1` countable models: that proof is by Ackerman, Freer and Knight. Nothing about manifolds is formalized. We did not run Lean.

Points 1 and 3 of the claim use the theorem of Ackerman, Freer and Knight in `vaught-conjecture-fails-for-infinitary-logic`. Points 2 and 4 are proved without it, except that `ℵ_1` is attained in point 4. The newer theorem for first-order logic, `first-order-vaught-conjecture-is-false`, is not needed.

**What we checked.** The statement, in the TeX source at this tag. We did not check the proof. Results that use this claim depend on that paper.
