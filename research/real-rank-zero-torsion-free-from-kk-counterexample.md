---
rg: 2
id: real-rank-zero-torsion-free-from-kk-counterexample
kind: route
title: Tensor powers of one projection have arbitrarily small trace, so the traces on an infinite direct sum are dense
target: torsion-free-real-rank-zero-reduced-cstar-exists
requires:
  - kadison-kaplansky-counterexample-exists
  - torsion-free-trace-defects-are-discrete-or-real-rank-zero
---

The group behind this is OpenAI's, as cited in `kadison-kaplansky-counterexample-exists`: a countable torsion-free group `G` and a projection `p` in `C*_r(G)` with `p ≠ 0, 1`. The canonical trace `τ` is faithful, so `t = τ(p)` lies strictly between 0 and 1.

Let `Γ` be the direct sum of countably infinitely many copies of `G`. It is countable and torsion-free. For every `k` the group `G^k` is a subgroup of `Γ`, so `C*_r(G^k) = C*_r(G) ⊗ … ⊗ C*_r(G)` (minimal tensor product, `k` factors) is a subalgebra of `C*_r(Γ)`, and the canonical trace of `Γ` restricts to the
product trace. So `p ⊗ … ⊗ p` is a projection in `C*_r(Γ)` of trace `t^k`. Hence the group `S = τ_*(K_0(C*_r(Γ)))` contains the positive numbers `t^k`, which tend to 0. So `S` is neither `Z` nor `(1/m)Z`. By the trichotomy in
`torsion-free-trace-defects-are-discrete-or-real-rank-zero`, `S` is dense in `R`, and `C*_r(Γ * Z)` has real rank zero. The group `Γ * Z` is countable, torsion-free and not trivial. ∎
