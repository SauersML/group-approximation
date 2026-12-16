---
rg: 2
id: tracially-divisible-unit-from-unital-toms-winter
kind: route
title: Toms–Winter makes the algebra absorb the Jiang–Su algebra, which contains all the dimension drop algebras that divide the unit
target: strict-comparison-forces-tracially-divisible-unit
requires:
  - stw18-unital-toms-winter
  - strict-comparison-unit-divisibility-equivalences
---

The theorem used is OpenAI's, as cited in `stw18-unital-toms-winter`. The step from it to the target is this:

Let `A` be as in the target. It is unital, stably finite and nuclear. So it is exact and has a tracial state: a unital stably finite C\*-algebra has a quasitrace (Blackadar and Handelman), and on an exact algebra quasitraces are traces (Haagerup).
By `stw18-unital-toms-winter`, `A ≅ A ⊗ Z`. The Jiang–Su algebra `Z` contains a unital copy of the dimension drop algebra `Z_{n,n+1}` for every
`n ≥ 2` (Jiang and Su), and `1 ⊗ Z` is a unital subalgebra of `A ⊗ Z`. So there is a unital `*`-homomorphism `Z_{n,n+1} → A` for every `n ≥ 2`. This is
item 5 of `strict-comparison-unit-divisibility-equivalences`, whose item 1 is the target. ∎
