---
rg: 2
id: cocompact-lattice-almost-reps-far-at-log-squared-defect
kind: claim
title: Torsion-free cocompact lattices with even-dimensional symmetric space have almost representations of operator-norm defect O((log k)^(-2)) in dimension k that stay far from every representation
distinct_from:
  sln-z-not-matricially-stable-for-n-at-least-4: that shows that operator-norm stability fails for SL_n(Z), n >= 4, with no control of the dimension; this gives a rate, for cocompact lattices.
  higher-rank-lattices-are-schatten-p-stable: that is the opposite direction, a lower bound for the defect of such maps in rank at least three.
---
Let `G` be a connected semisimple Lie group with finite centre and no compact factors, and let `Γ < G` be a torsion-free cocompact lattice that embeds in
`GL_t(F)` for some number field `F`; arithmetic lattices do. Suppose that the symmetric space `Y = G/K` has positive even dimension. Fix a finite presentation
`<X | R>` of `Γ`.

**Statement.** There are constants `C, ε_0 > 0`, integers `k_j -> ∞` and maps `φ_j : X -> U(k_j)` such that
- `‖φ_j(r) − 1‖ ≤ C (log k_j)^(-2)` for all `r ∈ R`, in operator norm;
- for every homomorphism `π : Γ -> U(k_j)`, `‖φ_j(x) − π(x)‖ ≥ ε_0` for some `x ∈ X`.

**Example.** Torsion-free cocompact lattices in `SL_5(R)` qualify, with `dim Y = 14`.

**Trust.** This node is unconditional. A comparison with a lower bound for such defects, which is conditional, is in
`higher-rank-lattices-are-schatten-p-stable`.

**Sources.** The construction is Gromov's: pull back a Bott bundle to a finite cover with large injectivity radius and push it forward.
Dadarlat, arXiv:2007.12655v2, Section 6, credits him with almost flat classes for a class of groups that contains these. Injectivity radius growing like the logarithm of the index
is standard for congruence covers. That such lattices are not stable in operator norm is Theorem 1.5 of
Bader-Lubotzky-Sauer-Weinberger, arXiv:2303.08943v2. Only the count of the dimension is added here. A search on 2026-12-15 (arXiv and the web) found no
statement of a rate for lattices.

**Not covered.** `SL_n(Z)`: it is not cocompact, and the top class used here vanishes on a noncompact quotient.
