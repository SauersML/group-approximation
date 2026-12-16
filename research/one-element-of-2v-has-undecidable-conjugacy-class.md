---
rg: 2
id: one-element-of-2v-has-undecidable-conjugacy-class
kind: claim
title: "Brin's group 2V has an element u such that no algorithm decides conjugacy to u, and the same u works in every group of homeomorphisms of a Cantor cube that contains 2V"
distinct_from:
  belk-bleak-2v-torsion-problem-is-undecidable: that is the torsion problem, which is used here; this is the conjugacy problem for one fixed element.
  ct-z-conjugacy-problem-is-undecidable: that concerns CT(Z), which is not known to contain 2V.
---

**ESTABLISHED (2026-12-16).** The argument was checked by an AI referee only.

**Notation.** `C = {0,1}^N` is the Cantor space. For a set `S` with at least two elements, let `2V` act on `C^S` through two
chosen coordinates `s_1`, `s_2` and trivially on the others.

**Statement.** There is an element `u` of `2V`, written down in the proof, with the following property. Let `S` be a set with
at least two elements, and let `H` be any group with `2V ≤ H ≤ Homeo(C^S)`. Then no algorithm decides, for a word `g` in the
generators of `2V`, whether `g` is conjugate to `u` in `H`. More precisely, there is a computable map `f ↦ F` on words in the
generators of `2V`, independent of `S` and `H`, such that for all `S` and `H` as above, `F` is conjugate to `u` in `H` if and
only if `f` has finite order.

**Consequences.**

1. Every finitely generated group `H` with `2V ≤ H ≤ Homeo(C^S)` has unsolvable conjugacy problem, already for conjugacy to
   one fixed element.

2. In particular this holds for every finitely generated twisted Brin--Thompson group `SV_G` with `|S| >= 2`. So the simple
   overgroups in `boone-higman-conjecture`, `boone-higman-compiler-never-runs-the-decider` and
   `decidable-groups-embed-in-f-infinity-simple-groups` all have unsolvable conjugacy problem.

**What was known.** V. Salo proved that `2V` has unsolvable conjugacy problem (*Conjugacy of reversible cellular automata*,
[arXiv:2011.07827](https://arxiv.org/abs/2011.07827), Theorem 4). In *Conjugacy problems in higher-dimensional Thompson
groups*, [arXiv:2610.11124](https://arxiv.org/abs/2610.11124) (October 2026, a preprint), Theorem 1.1, Corollary 7.2 and
Proposition 7.3, he proves the same for topological conjugacy and for all finitely generated overgroups of `2V` in the
homeomorphism group. His Theorem 1.1 allows a product with an identity map. So for countable `S`, consequence 1 without the
words "one fixed element", and consequence 2, follow from his theorem. **What is added here** is that one of the two elements
can be fixed once and for all, and a short proof from the torsion theorem of Belk and Bleak. In Salo's theorem both elements
depend on the Turing machine, and in his conjugate pairs both have finite order, while a fixed element with this property
must have infinite order. Searches on 2026-12-15 found no statement for a fixed element.
