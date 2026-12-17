---
rg: 2
id: some-perfect-group-has-open-relator-maps-at-models
kind: claim
title: "Some perfect group has nontrivial matrix models with errors going to 0 at which every small change of the relators has a bounded price"
refuted_by:
  - relator-map-is-never-open-at-models-of-perfect-groups
---

**REFUTED** by `relator-map-is-never-open-at-models-of-perfect-groups`.

**Statement.** There are a finitely presented perfect group `G = <S | R>`, a number `c > 0` and tuples `U_k` of unitary matrices with `e(U_k) → 0`, with `d(U_k)` bounded below, and with `c(U_k) ≥ c`. The notation is the one of the page that refutes it.

**Why it was wanted.** If the relator maps were open at a bounded price at all near-representations, Newton's method would correct each of them, and a perfect group without finite-dimensional representations would not be MF. The statement asks only that this happens at some near-representations that are not close to the trivial one. See `non-mf-via-shadow-prices-of-a-best-model`.
