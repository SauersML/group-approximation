---
rg: 2
id: deligne-class-norm-bounded-below-in-genus-at-least-5
kind: claim
title: For g >= 5 and m >= 3 the Deligne class mod m has a uniform positive Hamming norm on all finite Sp(2g,Z)-actions (conditional on Thom's preprint)
distinct_from:
  deligne-class-finite-action-norms-vanish: that asks for infimum zero in genus 2; this gives a positive infimum in genus at least 5.
  deligne-class-congruence-cosystole-bounded-below: that asks for a lower bound along congruence covers in genus 2, which is open; this gives one on all finite actions in genus at least 5.
  gohla-thom-class-norm-drops-under-weak-containment: that imports lower bounds from high-dimensional expansion for p-adic lattices; here the bound comes from nonsoficity.
---
Let `g ≥ 5` and `m ≥ 3`. Fix a finite presentation `<S | R>` of `Γ = Sp(2g,Z)` and lifts of `S` to `E_g/mZ`, the central extension of `Γ` by `Z/m` of
`thom-deligne-extensions-nonsofic-in-genus-at-least-5`. Let `α_m ∈ H^2(Γ, Z/m)` be its class. For a finite nonempty `Γ`-set `X` let `ν_X(α_m)` be the least
proportion of defective cells `(x, r) ∈ X × R` over all maps `b : S × X -> Z/m`, as in
`finite-actions-with-vanishing-class-norm-make-extension-sofic`.

**Statement.** There is `ε > 0`, depending on `g`, `m` and the presentation, with `ν_X(α_m) ≥ ε` for every finite nonempty `Γ`-set `X`. In particular the bound holds
for `X = Γ/Γ(N)`, for all `N`.

**What it says.** Deligne's theorem gives `ν_X(α_m) > 0` for each `X`. The bound here is uniform in `X`. The proof is by contradiction and gives no value of
`ε`.

**Trust.** It rests on Thom's preprint of 15 December 2026, which is not refereed. It says nothing about genus 2, 3 or 4.
