---
rg: 2
id: deligne-class-norm-bounded-below-in-genus-at-least-5-proof
kind: route
title: Vanishing norms would make the nonsofic extension sofic
target: deligne-class-norm-bounded-below-in-genus-at-least-5
requires: [thom-deligne-extensions-nonsofic-in-genus-at-least-5, finite-actions-with-vanishing-class-norm-make-extension-sofic]
---
`Γ = Sp(2g,Z)` is finitely presented and residually finite, and `E_g/mZ` is a central extension of `Γ` by the finite abelian group `Z/m`, with class `α_m`.
If no `ε` worked, then `inf_X ν_X(α_m) = 0` over finite nonempty `Γ`-sets, and `finite-actions-with-vanishing-class-norm-make-extension-sofic` would make
`E_g/mZ` sofic. This contradicts item 2 of `thom-deligne-extensions-nonsofic-in-genus-at-least-5`. QED
