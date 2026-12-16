---
rg: 2
id: finite-by-sp10-z-inverse-n-lattice-sofic-iff-rf
kind: claim
title: For g >= 5 and N >= 1, extensions of finite-index subgroups of Sp(2g,Z[1/N]) with finite kernel are sofic only if they are residually finite, and those with countable central kernel only if they split virtually (given Thom's preprint)
distinct_from:
  finite-by-sp10z-lattice-sofic-iff-rf: that is the case N = 1; for N > 1 root groups are not finitely generated, and there are new extensions, such as the double cover, which is residually finite over Z and not over Z[1/p].
  finite-by-sl6-s-integer-lattice-sofic-iff-rf: that is the statement for SL(d) over all rings of S-integers; this is for the symplectic group over Z[1/N].
---

**Statement** (given `thom-uniform-lifts-along-kazhdan-subgroups`, from an unrefereed preprint). Let `g >= 5`, `N >= 1`, and let `Upsilon` be a subgroup of finite index in `Sp(2g,Z[1/N])`.

1. Let `W` be a group with a finite normal subgroup whose quotient is isomorphic to `Upsilon`. Then `W` is sofic if and only if `W` is residually finite.
2. Let `W` be a central extension of `Upsilon` by a countable abelian group `A`. Then `W` is sofic if and only if the extension splits over a subgroup of finite index in `Upsilon`. If `A` is finitely generated, this holds if and only if `W` is residually finite.

**Trust.** Everything uses Section 2 of Thom, https://arxiv.org/abs/2612.24298 (15 December 2026, not refereed). Item 2 also uses `central-extensions-sofic-iff-virtually-split`, and through it Corollary C of the same preprint, the theorem of Li and Sun on the cohomology of congruence groups, and the congruence subgroup theorem. The other published inputs are those of `finite-by-sp10z-lattice-sofic-iff-rf`; finite presentability and property (T) of `Sp(2g,Z[1/N])`, and property (T) of `Sp(2h,Z[1/N])` for `h >= 2`; and the theorems of Shalom, of Serre, and of Elek and Szabo quoted in `finite-by-sl6-s-integer-lattice-sofic-iff-rf`.

**What does not follow.** Nothing is said about `g <= 4` or about approximation by unitary matrices. Other rings of `S`-integers are not treated, because the algebraic lemma `deep-trivial-symplectic-root-words-commute` is stated for the rings `Z/M` only. This is not a priority claim; for what is known see `finite-by-sl6-s-integer-lattice-sofic-iff-rf`.
