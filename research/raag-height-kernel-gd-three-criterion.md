---
rg: 2
id: raag-height-kernel-gd-three-criterion
kind: claim
title: Granting solvability of nonsingular systems over groups, if a finite connected flag 2-complex L has H_2 = 0 and H_1 free but is not aspherical or has a fundamental group that is not locally indicable, its Bestvina--Brady kernel has cohomological dimension 2 and geometric dimension 3
distinct_from:
  acyclic-nonaspherical-l-refutes-eilenberg-ganea-or-whitehead: that is a dichotomy for acyclic non-aspherical L; this decides the geometric dimension, allows H_1(L) to be nonzero, and also covers aspherical acyclic L.
  bestvina-brady-poincare-kernel-has-geometric-dimension-three: that is the single case of a spine of the Poincaré homology sphere.
  bb-kernel-gd-two-if-l-lies-in-contractible-2-complex: that is a sufficient condition for geometric dimension at most 2; this gives necessary conditions.
---

Let `L` be a nonempty finite connected flag complex of dimension at most 2. Let `A_L` be the
right-angled Artin group of its 1-skeleton, and `H_L` the kernel of the map `A_L -> Z` that sends
every standard generator to 1.

1. **Cohomological dimension.** If `H_2(L; Z) = 0` and `H_1(L; Z)` is torsion-free, then the trivial
   module `Z` has a free resolution of length 2 over `Z[H_L]`. So `cd H_L <= 2`.
2. **Retraction.** If `H_L` has a classifying space of dimension at most 2, there are a contractible
   simplicial complex `Y` of dimension at most 2, a finite connected subcomplex `P` of `Y`, and maps
   `g: L -> P` and `r: P -> L` with `r g` homotopic to the identity of `L`.
3. **Consequences of geometric dimension at most 2.** In the situation of part 2:
   - every map from a finite connected 2-complex `X` with `H_1(X; Q) = 0` to `L` is nullhomotopic;
   - `L` is aspherical and `pi_1(L)` is locally indicable;
   - `H_2(L; Z) = 0` and `H_1(L; Z)` is free abelian.
4. **Counterexamples to Eilenberg--Ganea.** Suppose `H_2(L; Z) = 0` and `H_1(L; Z)` is torsion-free.
   If `L` is not aspherical, or `pi_1(L)` is not locally indicable, then `cd H_L = 2` and
   `gd H_L = 3`. In particular this holds for every acyclic `L` that is not contractible.

**Status.** Proved in `raag-height-kernel-gd-three-criterion-proof` from
`b1-zero-2-complexes-map-trivially-into-class-s`. That claim is a theorem of an unrefereed preprint
(arXiv:2612.22493) and is conditional on this graph. Parts 1 and 2 do not use it.

**What is new.** A counterexample to Eilenberg--Ganea was already claimed: OpenAI, *A finitely
generated counterexample to the Eilenberg--Ganea conjecture*, 23 September 2026, for one acyclic `L`
with a nontrivial representation of `pi_1(L)` in SU(2). arXiv:2612.22493 notes that the Whitehead
conjecture together with Bestvina--Brady Theorem 8.7 refutes Eilenberg--Ganea; the version for every
non-aspherical acyclic `L` is `acyclic-nonaspherical-l-refutes-eilenberg-ganea-or-whitehead`. Part 4
needs neither a representation nor non-asphericity. For example, `L` may be a flag triangulation of
the presentation complex of Higman's four-generator group. It is acyclic and aspherical, and its
fundamental group is nontrivial without nontrivial finite-dimensional linear representations.

Part 4 allows `H_1(L) != 0`, but wedges give nothing new there: if `L` is a wedge of `L_1` and `L_2`
at a vertex, then `H_L` is the free product of `H_(L_1)` and `H_(L_2)`.

No statement of this generality was found in the searches of 2026-12-15, which were not exhaustive.

**Open.** Which `L` have `gd H_L <= 2`? By `bb-kernel-gd-two-if-l-lies-in-contractible-2-complex`, `gd H_L <= 2`
when `L` lies in a contractible 2-complex. Part 2 gives only that `L` is a homotopy retract of a
finite subcomplex of one. Granting `b1-zero-2-complexes-map-trivially-into-class-s`, the two agree for
acyclic `L`: both then say that `L` is contractible.
