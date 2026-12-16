---
rg: 2
id: freeness-test-for-rational-pairs-with-unipotent-citation
kind: route
title: "Import Wang's Lean theorems on free groups of rational matrices with a unipotent (not run by us)"
target: freeness-test-for-rational-pairs-with-unipotent
requires: []
---
Citation import, at statement level. This route is as reliable as its source: a formal proof that we have not run.

**Source.** `Challenge.lean` and `Solution.lean` in the folder `two-parabolic-groups/Palomar/Freeness`, and `two-parabolic-groups/Statement.lean`, github.com/wingsyuyi-satori/math-research at commit `6ab2d0a6123460eebd6c58ccac05762cde25f005`. By the paper the proofs use only `propext`, `Classical.choice` and `Quot.sound`. The folder is named after the Palomar registry, but the README says that no registration is requested by it.

**From the Lean statements to the claim.** The statement file imports only Mathlib. The definitions of the eight statements have the same text in `Challenge.lean` and in `Statement.lean`, on which the proofs rest.

| Point | Lean statement |
|---|---|
| 1 | `oneParabolic`: the homomorphism from the free group on two letters to `X`, `Y` is injective if and only if the condition holds |
| 2 | `rational`; also `kimKoberda` (over the complex numbers, other normalization) and `kernel` |
| 3 | `discreteFree`, `discreteVirtuallyFree`; the topology is the usual one on matrices of rational numbers |
| 4 | `cuspGap`: the trace minus 2 is 0 or at least 16 |
| 5 | `yaari` |

That `t + nd` is the trace of `X Y^n` follows from `(Y - 1)^2 = 0`: then `Y^n = 1 + n(Y - 1)` and `tr(X Y^n) = t + n(tr(XY) - t)`. A rational matrix group is discrete in `SL_2(Q)` with the usual topology if and only if it is discrete in `SL_2(R)`.
