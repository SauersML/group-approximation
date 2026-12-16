---
rg: 2
id: metaplectic-groups-over-local-fields-are-nonsofic
kind: claim
title: For d >= 6 and a local field F of characteristic 0, every topological central extension of SL(d,F) by a finite group that does not split is nonsofic as an abstract group (given Thom's preprint)
distinct_from:
  double-covers-over-z-inverse-p-are-nonsofic: that treats the covers of the real groups SL(d,R) and Sp(2g,R); this treats the metaplectic covers of SL(d) over p-adic fields.
  gohla-thom-stable-base-nonsofic-extension: that is a conditional theorem on cocompact lattices in p-adic groups, assuming stability; this has no stability assumption but is about non-cocompact S-arithmetic lattices.
---

**Statement** (given `thom-uniform-lifts-along-kazhdan-subgroups`, from an unrefereed preprint). Let `d >= 6`, and let `F` be a local field of characteristic 0, that is `R`, `C` or a finite extension of some `Q_p`. Let `1 -> C -> E -> SL(d,F) -> 1` be a topological central extension with `C` finite. Then `E` is sofic as an abstract group if and only if the extension splits. (Topological and abstract splitting are the same here: an abstract splitting is given on each root group by the only homomorphic lift, which is continuous.)

More precisely, let `F` be a finite extension of `Q_p` and let the extension be nonsplit. Then there is a totally real number field `K` with exactly one place `v` above `p`, with `K_v = F`, such that the preimage in `E` of every finite-index subgroup of `SL(d,O_K[1/p])` is not sofic.

**Example.** For an odd prime `p` the group `SL(d,Q_p)` has a topological central extension by the cyclic group of order `p - 1`, given by the norm residue symbol. Its restriction to `SL(d,Z[1/p])` is not sofic for `d >= 6`, and the same holds for its quotients by proper subgroups of the central kernel `Z/(p-1)`.

**Trust.** Section 2 of Thom, https://arxiv.org/abs/2612.24298 (15 December 2026, not refereed), and Moore, *Group extensions of p-adic and adelic linear groups*, Publ. Math. IHES 35 (1968), 5--70, for the topological central extensions of `SL(d,F)` and for the exact sequence of the norm residue symbols of a number field. The congruence subgroup theorem of Bass, Milnor and Serre for `O_K[1/p]`.

This is not a priority claim. For what is known on p-adic Deligne extensions see `finite-by-sl6-s-integer-lattice-sofic-iff-rf`.
