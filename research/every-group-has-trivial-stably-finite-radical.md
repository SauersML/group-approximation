---
rg: 2
id: every-group-has-trivial-stably-finite-radical
kind: claim
title: Every group embeds in the unitary group of a finite von Neumann algebra, so no argument that holds in all finite von Neumann algebras can prove that a group is not MF
distinct_from:
  kazhdan-mapping-tori-have-proper-stably-finite-radical: That shows for mapping tori of MF Kazhdan groups that the stably-finite radical is smaller than the fibre; this shows in one line that it is trivial for every group.
---

**ESTABLISHED.** Proof: `every-group-has-trivial-stably-finite-radical-proof`.

For a group `G` let `Rad_sf(G)` be the intersection of the kernels of all homomorphisms from `G` to unitary groups of unital stably finite C*-algebras.

**Statement.** For every group `G` the left regular representation is an injective homomorphism from `G` to the unitary group of the finite von Neumann algebra `L(G)`, with `||g - 1|| >= sqrt 2` for every `g` other than 1. So `Rad_sf(G) = 1`.

## What this rules out
A proof that an element dies in every matrix model can't consist only of steps that hold in every finite von Neumann algebra with a faithful normal trace. These tools are not enough by themselves:
- no projection is equivalent to a proper part of itself, in all matrix sizes;
- a faithful trace, and the comparison of projections by their trace (this comparison needs a factor; if `L(G)` is not one, take `L(G * Z)`, which is a factor for every nontrivial `G` and contains `G` too);
- functional calculus, logarithms of unitaries, the Fuglede-Kadison determinant.

Some step must be true for matrices and false in `L(G)`. Examples of such facts:
- the matrix algebra has finite linear dimension, so a subalgebra isn't conjugate to a proper part of itself;
- every matrix has an eigenvector, and there are smallest projections;
- the traces of projections are multiples of `1/n`;
- the unitary group is compact in the norm.
