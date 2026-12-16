---
rg: 2
id: finite-by-sl6-s-integer-lattice-sofic-iff-rf
kind: claim
title: For d >= 6 and every ring O_S of S-integers in a number field, extensions of finite-index subgroups of SL(d,O_S) with finite kernel are sofic only if they are residually finite (given Section 2 of Thom's preprint)
distinct_from:
  finite-by-sl6-number-ring-lattice-sofic-iff-rf: that is the case S empty, where root groups are finitely generated; here they are not, and the primes in S have to be removed from the lifts first.
  uniform-lifts-over-s-integers-avoid-the-primes-in-s: that is the new step for S-integers, about lifts of root groups; this is the theorem on extensions.
---

**Setting.** `K` is a number field with ring of integers `O`, `S` a finite set of finite places, `O_S` the ring of `S`-integers, and `Upsilon` a subgroup of finite index in `SL(d,O_S)`. For example `O_S = Z[1/p]`.

**Statement.** Items 1 and 2 are given `thom-uniform-lifts-along-kazhdan-subgroups`, from an unrefereed preprint.

1. Let `d >= 6`, and let `W` be a group with a finite normal subgroup `N` such that `W/N` is isomorphic to `Upsilon`. Then `W` is sofic if and only if `W` is residually finite.
2. Let `d >= 6`, and let `W` be a central extension of `Upsilon` by a countable abelian group `A`. Then `W` is sofic if and only if the extension splits over a subgroup of finite index in `Upsilon`. If `A` is finitely generated, this holds if and only if `W` is residually finite.
3. Let `d >= 4`, and let `W` be a central extension of `Upsilon` by a torsion-free countable abelian group. Then the extension splits over a subgroup of finite index, so `W` is sofic. This item does not use Thom's preprint.

**Examples of groups that are not sofic.** See `double-covers-over-z-inverse-p-are-nonsofic` and `metaplectic-groups-over-local-fields-are-nonsofic`.

**Trust.** Items 1 and 2 use Section 2 of Thom, https://arxiv.org/abs/2612.24298 (15 December 2026, not refereed). Items 2 and 3 use Theorem C of Bader and Sauer, https://arxiv.org/abs/2308.06517, and the theorem of Elek and Szabo on extensions of sofic groups by amenable groups. The other published inputs to item 1 are those of `finite-by-sl6-number-ring-lattice-sofic-iff-rf`; finite presentability and property (T) of `SL(m,O_S)` for `m >= 3`; relative property (T) of `(EL(2,R) x| R^2, R^2)` for finitely generated commutative rings `R` (Shalom, *Bounded generation and Kazhdan's property (T)*, Publ. Math. IHES 90 (1999), 145--168); and Serre's theorem that (T) passes from `G/C`, `C` central, to `G` if `G` has finite abelianization (Bekka, de la Harpe and Valette, *Kazhdan's property (T)*, Theorem 1.7.11).

**What is known.** Gohla and Thom, https://arxiv.org/abs/2403.09582, and Chapman, Dikstein and Lubotzky, https://arxiv.org/abs/2410.02913, show that certain central extensions of cocompact lattices in p-adic symplectic groups are not sofic if the lattices are stable in a weak sense. Those lattices have no unipotent elements and are not treated here. The section "Work in preparation" of Thom's preprint announces stability for arithmetic subgroups over number fields; it does not mention `S`-integers. Two web searches on 2026-12-15 found nothing on soficity of extensions of `S`-arithmetic groups beyond these papers. This is not a priority claim.

**What does not follow.** Nothing is said about `d <= 3`, about `d = 4, 5` with torsion in the kernel, about function fields, about infinite kernels that are not central, or about approximation by unitary matrices.

## Attempts

**Function fields.** For `O_S = F_q[t]` the first step fails. The root group is an infinite elementary abelian group. A lift of a finite piece of it is an action of a finite vector space, and nothing forces it to factor through an ideal of finite index. In characteristic 0 this is automatic, because the additive group of `O` is finitely generated. What would revive it: a version of fact (c) for a central subgroup that is finitely generated only as a module over a Kazhdan group acting on it.

**Smaller d.** As in `finite-by-sl6-number-ring-lattice-sofic-iff-rf`: for `d = 5` the middle block `SL(2,O_S)` does not have (T).
