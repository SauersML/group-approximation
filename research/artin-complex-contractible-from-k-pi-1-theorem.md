---
rg: 2
id: artin-complex-contractible-from-k-pi-1-theorem
kind: route
title: The K(π,1) theorem makes all Deligne complexes contractible, and a nerve argument carries this over to the Artin complex
target: artin-complex-contractible-when-coxeter-group-infinite
requires:
  - artin-group-k-pi-1-conjecture
  - deligne-connectivity-iff-artin-complex-connectivity
---

The theorem used is OpenAI's, as cited in `artin-group-k-pi-1-conjecture`: for every finite Coxeter graph the Salvetti complex of the Artin group `A` is aspherical. Charney and Davis (J. Amer. Math. Soc. 8 (1995)) showed that the modified Deligne
complex `Φ(A)` is homotopy equivalent to the universal cover of the Salvetti complex. So `Φ(A)` is contractible for every finite Coxeter graph. Item 2 of `deligne-connectivity-iff-artin-complex-connectivity`, with `k = ∞`, says that then `Δ(A)` is
contractible for every finite Coxeter graph with infinite Coxeter group. ∎
