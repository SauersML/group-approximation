---
rg: 2
id: weak-stability-centralizer-h-even-linear-case
kind: route
title: Finitely generated linear groups are residually finite and have gamma-elements, so the general vanishing theorem applies
target: weak-matricial-stability-kills-centralizer-even-cohomology
requires:
  - qd-gamma-weak-stability-kills-centralizer-h-even
---
Let `G ⊂ GL_n(K)` be finitely generated and weakly matricially stable.
1. **Quasidiagonal.** `G` is residually finite by Malcev's theorem. So its finite-dimensional unitary representations
   separate points, and `G` is quasidiagonal by Dadarlat, arXiv:2007.12655v2, Remark 3.5(i).
2. **Gamma-element.** Linear groups embed uniformly in a Hilbert space (Guentner-Higson-Weinberger), and a countable
   discrete group with such an embedding has a gamma-element (Tu). Both are quoted in the introduction of the same
   paper, which uses them in the same way to prove its Corollary 1.3.
3. **Conclusion.** `qd-gamma-weak-stability-kills-centralizer-h-even`, hypothesis (W), gives `H^(2k)(Z_G(g); Q) = 0` for
   every finite-order `g ∈ G` and every `k ≥ 1`.
