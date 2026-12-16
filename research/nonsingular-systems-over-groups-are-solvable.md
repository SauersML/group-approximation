---
rg: 2
id: nonsingular-systems-over-groups-are-solvable
kind: claim
title: Every system of equations over a group whose exponent rows are linearly independent over Q is solvable in an overgroup
distinct_from:
  kervaire-laudenbach-nonsingular-conjecture: that is the case of one equation in one unknown; this allows any set of unknowns and equations with linearly independent exponent rows (Howie's conjecture).
  kervaire-laudenbach-holds-for-hyperlinear: that covers hyperlinear coefficient groups only; this is for every coefficient group.
---

**Statement.** Let `G` be a group, `F` the free group on a set `T`, and `(w_i)`, `i` in `I`, a
family in `G * F`. Let `a_i` in `Z^(T)` be the vector of exponent sums of `w_i` in the letters of
`T`. If the `a_i` are linearly independent over `Q`, then `G -> (G * F)/<<w_i : i in I>>` is
injective.

**Reduction to finite systems.** An element of `G` killed in the quotient is a product of finitely
many conjugates of relators. Only finitely many equations and letters occur in that product, and
the finite subsystem still has independent rows. So the finite case implies the general case.

## Status (checked 2026-12-15)

**ESTABLISHED (literature import).** OpenAI, *Nonsingular systems of equations over arbitrary groups*,
5 October 2026
(https://raw.githubusercontent.com/openai/math/main/preprints/Nonsingular-systems-of-equations-over-arbitrary-groups-October-5-2026/nonsingular-systems-over-arbitrary-groups.pdf).
Its Theorem 1 is the finite case above, and its Remark 5.1 is the reduction above. The route
`nonsingular-systems-over-groups-are-solvable-citation` gives an outline of the proof.
- Three agents read all 16 pages and found no gap: the author of the route, `ga-audit`, and a fresh
  reviewer whose review is on record.
- Bartholdi, Ionin, Kuzminskiy and Mikhailov (arXiv:2612.22493, 14 December 2026) use the theorem
  and report a Lean 4 proof of their own result. By its README it includes the case they need: as many equations as
  unknowns, with exponent matrix the identity (`IdentitySystem/Main.lean`). It was not run here.
- OpenAI's own Lean statement belongs to its earlier preprint *The Kervaire theorem for groups* and is
  narrower: one unknown, one equation, exponent sum 1 or -1. This is the reading of two outside groups quoted at
  https://wcook04.github.io/plectis-atlas/families/256.html.

**Kourovka 18.87(a)** (V. A. Roman'kov) is the finite case. It asks whether every system of equations over a group `G` has a solution in some group containing `G` if the matrix of exponent sums has rank equal to the number of equations. Such a solution exists if and only if `G` embeds in the quotient above: a solution gives a homomorphism from the quotient that is the identity on `G`. The [Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), version of 14 December 2026, marks part (a) as proved by a preprint of OpenAI, an AI solution confirmed by N. V. Bogachev. Parts (b) and (c) ask for a nilpotent or soluble larger group if `G` is nilpotent or soluble; the Notebook lists no answer to them.

## What it gives

- `kervaire-laudenbach-nonsingular-conjecture`, as the case of one equation in one unknown.
- `b1-zero-2-complexes-map-trivially-into-class-s`, and through it the Whitehead asphericity
  conjecture.
