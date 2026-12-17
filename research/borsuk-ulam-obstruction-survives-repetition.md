---
rg: 2
id: borsuk-ulam-obstruction-survives-repetition
kind: claim
title: "Some finite free complex carries no equivariant map between two representations of a finite group, however often both are repeated"
refuted_by:
  - repeated-models-carry-every-free-finite-symmetry
---

**REFUTED** by `repeated-models-carry-every-free-finite-symmetry`.

**Statement.** There are a finite group `Γ`, a finite free `Γ`-CW complex `X`, a number `n ≥ 1` and two representations `α, β : Γ → U(n)` such that for no `N ≥ 1` there is a continuous map `f : X → U(nN)` with

    f(gx) = (α(g) ⊗ 1_N) f(x) (β(g) ⊗ 1_N)*      for all g in Γ, x in X.

**Why it was wanted.** An obstruction of this kind would survive when a near-representation of a group is repeated. A proof that a group is not MF by means of one fixed finite free complex needs it: see `non-mf-via-borsuk-ulam-on-one-finite-space`.
