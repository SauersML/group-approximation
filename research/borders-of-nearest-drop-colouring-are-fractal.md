---
rg: 2
id: borders-of-nearest-drop-colouring-are-fractal
kind: claim
title: "Reported: when every new raindrop takes the colour of the nearest earlier drop, the final borders have dimension strictly between d-1 and d (theorem of Basdevant, Blanc, Curien and Singh, 2023; asked by David Aldous)"
---

**In plain words.** Put one red and one blue dot on a square. Then let drops fall at random places, one after the other, for ever. Every drop takes the colour of the nearest drop that is already there. In the end the square is divided into a red and a blue country. How rough is the border? The answer: rougher than any ordinary curve, but it does not fill any area. Its fractal dimension is strictly larger than 1 and strictly smaller than 2.

## Whose result this is

* **The question** was asked by David Aldous on his list of open problems, [*Topological properties of a random partition of the plane*](https://www.stat.berkeley.edu/~aldous/Research/OP/partition.html), and in Section 5.3.3 of his paper *Random partitions of the plane via Poissonian coloring and a self-similar process of coalescing planar partitions*, Ann. Probab. 46 (2018), 2000-2037, [arXiv:1701.00131](https://arxiv.org/abs/1701.00131). The page asks in particular whether the borders have fractal dimension greater than 1. On 16 December 2026 it did not yet mention the answer below.
* **The answer:** Anne-Laure Basdevant, Guillaume Blanc, Nicolas Curien and Arvind Singh, *Fractal properties of the frontier in Poissonian coloring*, ALEA 20 (2023), 1565-1586, [arXiv:2302.07254](https://arxiv.org/abs/2302.07254), Theorem 1.1.
* **Area zero** (Conjecture 3 of Aldous) had been proved earlier for a very similar model by John Preater, *A species of voter model driven by immigration*, Statist. Probab. Lett. 79 (2009), 2131-2137.

Nothing on this page is ours.

## Statement

Let `R_0` and `B_0` be two different points of the cube `[0,1]^d`, `d >= 2`, one red and one blue. Let `X_1, X_2, ...` be independent uniform points of the cube. Each `X_n` gets the colour of the nearest point among `R_0, B_0, X_1, ..., X_{n-1}`. Let `R` and `B` be the closures of the sets of all red and all blue points, and let `F = R ∩ B`. Then almost surely

`d - 1 < dim_H F < d`.

No value of the dimension is known. Aldous's page reports an estimate of about 1.26 in the plane, from simulations by Marc Barthelemy.

## What stays open

The same paper lists three questions about the plane that it leaves open: whether the border is a countable union of curves, whether these curves are simple, and whether a red segment keeps a positive distance from blue. They are on the page `aldous-nearest-colour-borders-are-curves`.
