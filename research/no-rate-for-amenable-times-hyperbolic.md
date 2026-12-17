---
rg: 2
id: no-rate-for-amenable-times-hyperbolic
kind: claim
title: "An infinite amenable factor destroys every rate: A x H with A infinite amenable and H torsion-free hyperbolic has orbit equivalent actions without a rate"
distinct_from:
  no-quantitative-ornstein-weiss-theorem: "That is for amenable groups. Here the group is a product with a hyperbolic group, which may even have property (T), and the work is to show that an orbit equivalence of the product cannot mix the two factors."
  no-quantitative-orbit-equivalence-for-free-products: "That is for free products, by another method."
---

**Status, 2026-12-16.** Proved in `no-rate-for-amenable-times-hyperbolic-proof`. Statement and proof were written by an AI agent. A second AI agent has redone every step and found both theorems correct as proved; its remarks are worked in. No human expert has checked it.

**In one sentence.** The rigid factor `H` protects the amenable factor `A`: every orbit equivalence between product actions of `A × H` contains, for almost every point of the space of `H`, an orbit equivalence between the actions of `A`, restricted to sets of positive measure, and there no rate exists.

## Statement

All actions are free and preserve a probability measure on a standard space without atoms. "`φ`-integrably orbit equivalent" means that there is an orbit equivalence for which both cocycles are `φ`-integrable.

**Theorem 1.** *Let `A` be an infinite, finitely generated, amenable group, let `H` be a torsion-free hyperbolic group that is not cyclic, and let `σ` be any free ergodic action of `H`. There is a free ergodic action `a_0` of `A` such that for every nondecreasing unbounded `φ` there is a free ergodic action `a` of `A` for which the actions `a × σ` and `a_0 × σ` of `A × H` are orbit equivalent, but not `φ`-integrably orbit equivalent.*

`H` may be a free group or a torsion-free cocompact lattice in `Sp(n,1)`, `n >= 2`, which has property (T). In the second case `H` itself has one rate, in the sense of `kazhdan-cocycles-into-hyperbolic-groups-have-one-rate`, but `Z × H` has none.

The proof needs a stable form of the theorem for `Z`, which is of interest by itself. For an ergodic transformation `T` and a set `E` of positive measure let `T_E` be the first return map to `E`.

**Theorem 2.** *For every nondecreasing unbounded `φ` there is an ergodic transformation `T`, an extension of the universal odometer (`x -> x + 1` on the profinite completion of `Z`), such that for no sets `E`, `B` of positive measure the maps `T_E` and `S_B` are `φ`-integrably orbit equivalent, where `S` is the universal odometer.* Here the measures of `E` and `B` are normalized, they may be different before.

## Consequence for the question "which groups have a rate?"

`Z × H` has no rate. This is a comment, not a theorem: an infinite amenable normal subgroup alone should not decide. In a group with property (T) such a subgroup is held fast in at least one respect, since a cocycle of a Kazhdan group into its centre is cohomologous to one with values in a finite group (Zimmer). We do not prove that such a group has a rate.

## What is not claimed

- Torsion in `H` is excluded only for convenience of the proof; it was not studied. General products `A × H` are not treated.
- As in the theorem for `Z`, both cocycles are used.
