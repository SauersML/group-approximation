---
rg: 2
id: non-mf-via-shadow-prices-of-a-best-model
kind: route
title: "Dead in its general form. A best matrix model of a given size has shadow prices; find a group that doesn't allow them"
target: nonhyperlinear-property-t-free-explicit-mf-witness
requires:
  - some-perfect-group-has-open-relator-maps-at-models
---

**This road is closed** in the form where all debts can be paid. The obstacle is a theorem: `relator-map-is-never-open-at-models-of-perfect-groups`.

**The idea.** Let `G = <S | R>` be a finitely presented perfect group without nontrivial finite-dimensional unitary representations. For near-representations by unitary `n × n` matrices with small enough errors there is a gap: either all generators are near 1, or one of them is at least a fixed distance away. Among those of the second kind and of size `n`, if there are any, one has the smallest error, because `U(n)` is compact. Call it `U`. Its error isn't 0. It is a local minimum, so no small change of the generators makes all relators better at the same rate. In the language of trade: the debt `(log r(U))_r` isn't in the image of the derivative `L_U`, so there is a linear form, a system of prices, that is 0 on this image and 1 on the debt. If a group allowed no such prices, it would not be MF.

**How far it got.** Prices are excluded if `L_U` is onto.

**Where it dies.** For a perfect group `L_U` is never onto at a bounded price, at any near-representation that is far from the trivial one and has small errors. Conjugation is a change of the generators that hardly changes the relators. In finite dimension this forces debts that can't be paid.

**What is not closed.**
- *Only the debt that really occurs has to be paid.* It is one vector, and nothing shows that all prices give it the value 0, or that they don't, for a given group. Higman's groups on five or more generators are perfect and MF, so for them such prices exist.
- *Only the changes that satisfy the identities among the relators have to be reached.* This is the known argument for stability by second cohomology.
