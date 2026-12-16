# Literature: can a nonsofic group have an MF reduced C*-algebra?

Written on 2026-12-15 for `nonsofic-reduced-mf-group-finite-amenable-radical`. It continues
`research/artifacts/mf-kazhdan-cstar-literature-status-2026-09-12.md`, which covers groups with property (T).

## What we found

1. **The question.** We found no printed answer and no printed statement of it.
2. **Property (T).** We found no infinite group with property (T) whose reduced C*-algebra is known to be MF. Magee and de la Salle (https://arxiv.org/abs/2312.03220) write that this is not known for `SL_3(Z)` and `SL_4(Z)`.
3. **Groups known to be MF in the strong sense** (norms in the reduced algebra, with traces) are all sofic, as far as we found: amenable groups, free groups, limit groups, right-angled Artin groups, closed hyperbolic 3-manifold groups, extensions `N x| F_r` with `N` amenable (Rainone and Schafhauser, https://arxiv.org/abs/1601.06090, Theorem 1.4), amalgams of amenable groups over a common normal subgroup (Schafhauser,
   https://arxiv.org/abs/2306.02498, Theorem 1.3), certain free-by-cyclic groups (2607.29571, Theorems 1.3 and 1.4), and what the closure theorems below make from them. The operations (P1)--(P7) of `strong-mf-closure-class-and-soficity` cannot lead out of the sofic groups. For extensions with amenable kernel (2306.02498, Lemma 3.1) this is not known.

## The closure theorems of 2026 and what each needs

| Paper | Result | What it needs |
|---|---|---|
| Gao, Kunnawalkam Elayavalli, Manzoor, Patchell, https://arxiv.org/abs/2603.24502v5, Theorem 1.1, Corollaries 1.2 and 1.3 | `G *_H (H x L)`; doubles `G *_H G`; graph products | `G` MF, `H` an intersection of subgroups of finite index, `L` residually finite and MF, `G` or `L` exact. Doubles: `H` as before. Graph products: residually finite, exact, MF vertex groups |
| Gao, Kunnawalkam Elayavalli, Mj, https://arxiv.org/abs/2607.29571, Theorems 1.1, 1.2, 1.5, 1.6 | semidirect products `N x| L`; generalized wreath products; graph wreath products | acting group exact and MF. Semidirect: `N` finitely generated, residually finite, amenable. Generalized wreath (Theorem 1.5): MF lamps, transitive action with separable point stabilizers; for direct sums also exact lamps, or that the infinite tensor power is MF. Graph wreath: residually finite, exact, MF lamps and a residually finite action on the graph |
| Ozawa, https://arxiv.org/abs/2604.22412v4, Proposition D | norms converge along a convergent sequence of marked groups | one modulus of uniform exactness for the whole sequence. The paper does not mention MF; the consequence for MF is `mf-reduced-passes-to-uniformly-exact-limits` |

Two more papers treat strong convergence of the pieces and not finite-dimensional models of a new group: Gao and Kunnawalkam Elayavalli, https://arxiv.org/abs/2604.14106 (Toeplitz algebras, general amalgams and HNN extensions; the authors say that their results "cannot produce finite-dimensional models for
strong convergence on their own"); Hayes, https://arxiv.org/abs/2610.30083 (reduced free products are uniformly continuous for strong convergence; the introduction notes that reduced free products of MF algebras with traces are MF, with no exactness assumed). Shulman, https://arxiv.org/abs/2603.13564, proves the MF property for full, not reduced, C*-algebras of certain amalgams.

## Where the known nonsofic groups stand

* **Criteria of Kun--Thom and of expander matchings.** They assume an infinite subgroup with property (T). A nonsofic group from these criteria with MF reduced algebra would give the example that is missing in point 2 (`reduced-mf-kazhdan-subgroup-gate`).
* **Nonsofic hyperbolic groups.** Their proofs do not use property (T), so the previous point does not apply to all of them. In the construction of Sandhu and Thom (https://arxiv.org/abs/2610.24836) property (T) appears in a free factor for almost every choice of the parameters
  (`sandhu-thom-groups-contain-kazhdan-free-factors`). For special parameters, and for the groups of https://arxiv.org/abs/2611.04599, we do not know whether there is an infinite subgroup with property (T).
* We found no paper on strong convergence that covers one of these hyperbolic groups. The hyperbolic groups for which it is known are residually finite.

## How much was read

* All of the text: 2603.24502, 2607.29571.
* In part: 2604.22412 (introduction, first part of Section 9), 2604.14106 (introduction), 2610.30083 (first two pages), 2610.24836 (Sections 1--3, most of 4), 2610.42140 (Sections 1--2, 5.4--6), 2612.02968 and 2612.24298 (first pages), 2608.02025 (first page).
* By the referee of `strong-mf-closure-class-and-soficity`, in part: 1601.06090, 2306.02498, 2401.04945, 2408.11724, 2408.15470, 1312.7682.
* Text search only: 2506.10902 (99 problems on nuclear C*-algebras), 2610.21080 (property (T) and representation growth).
* Abstract only: 2603.13564, 2602.11905, 2504.08988, and the surveys 2503.21619, 2507.00346, 2510.12520 (the first and the last were read in part for the page of 2026-09-12).

Searches on 2026-12-15: this graph; the arXiv interface with "matricial field", "strong convergence" with "unitary representations", "strongly convergent" with "hyperbolic groups", "sofic" with "MF"; about ten web searches that combined strong convergence or MF reduced group C*-algebras with nonsofic groups, property (T), hyperbolic
groups, small cancellation, and Zenodo. The search was not exhaustive.

**Two sites, two numberings.** hexagonmath.org gives its papers numbers that look like arXiv numbers but are independent of them. *A countable group that is hyperlinear and not sofic* is https://hexagonmath.org/2611.01103, contributed by Peter Burton, with a Lean proof registered as PALOMAR-2026-11-26-000010. The paper arXiv:2611.01103 is about
something else. The later arXiv paper of Burton and Juschenko on this group is https://arxiv.org/abs/2612.02968, Theorems A to C.
