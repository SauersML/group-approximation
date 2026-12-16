---
rg: 2
id: hilbert-cube-bauer-strict-comparison-indivisible-unit-exists
kind: claim
title: A nuclear strict-comparison algebra with Bauer Hilbert cube boundary and indivisible unit exists
distinct_from:
  stw27-strict-comparison-non-pure-algebra-exists: that asks for any nuclear strict-comparison algebra that is not pure; this fixes a Bauer simplex with Hilbert cube boundary and asks for failure at the unit.
  ash-strict-comparison-rank-gap-algebra-exists: that asks for an ASH algebra with a rank gap and no tracial restriction; this fixes the tracial boundary and allows any building blocks.
  nontrivial-w-star-bundle-with-r-fibres-exists: that asks for a nontrivial hyperfinite W*-bundle with no C*-algebra and no comparison; a witness here gives one over the Hilbert cube, with strict comparison on top.
artifacts:
  - research/artifacts/ex-tw-c-space-unit-division-part4-2026-09-13.md
refuted_by: [stw99-problem-xviii-toms-winter-conjecture]
---

**REFUTED (2026-12-16)** by `stw99-problem-xviii-toms-winter-conjecture`. Such an algebra would be `Z`-stable, by OpenAI, [*Cuntz comparison and Jiang–Su absorption*](https://github.com/openai/math/tree/main/preprints/Cuntz-comparison-and-Jiang-Su-absorption-September-23-2026), 23 September 2026, Theorem 1.1, and the unit of a `Z`-stable algebra is tracially divisible by every `N`. What follows was written before we knew this.

There is a unital, simple, separable, nuclear, non-elementary
C*-algebra `A` with strict comparison of positive elements, whose trace simplex is
Bauer with extreme boundary homeomorphic to the Hilbert cube `Q`, and whose unit is
not tracially `N`-divisible for some `N`.

Such an `A` is not pure (`bauer-strict-comparison-pure-iff-divisible-unit`), so it
refutes STW XXVII(1) and Toms–Winter (route
`stw27-counterexample-from-hilbert-cube-indivisible-unit`). An exact non-nuclear
analogue does not exist either, by Theorem 5.1 and Corollary 5.2 of the same paper.

**What a witness must satisfy** (each item names its source on main).
- **Confinement.** `ℓ_A(ω) ≤ 2^{−c/ω}` for some `c > 0` and all small `ω`: local
  divisions of matrix size `N` live on sets of `ρ`-diameter about `2^{−cN}`
  (`bauer-unit-division-metric-order-criterion`, review PASS). At a fixed defect `κ_0` the
  confinement is exponential in `N` alone: `ℓ_A(N, κ_0) ≤ 16 · 2^{−κ_0 N}`
  (`bauer-unit-division-defect-uniform-criterion`, unreviewed).
- **Nontrivial bundle.** Its strict closure is a nontrivial R-fibre W*-bundle over
  `Q`. A trivial bundle gives uniform Gamma
  (`bauer-uniform-gamma-iff-trivial-tracial-bundle`), and uniform Gamma with strict
  comparison gives `Z`-stability (`uniform-gamma-algebras-satisfy-toms-winter`).
  Nontrivial bundles over bases containing a Hilbert cube now exist without comparison:
  the Pauli tower (`pauli-tower-bundle-has-scalar-point-property`, lane
  `ex2-tw-unsplittable-tails`, unreviewed). So bundle nontriviality is no longer the barrier;
  simplicity and strict comparison are.
- **Tracial eigenvalue rigidity.** Some `ε_0 > 0` works for every self-adjoint `h ∈ A`: at some
  extreme trace `λ`, `π_λ(h)` has an eigenprojection of trace at least `ε_0`
  (`bauer-strict-comparison-unit-divides-iff-atomless-element`, unreviewed).
  - In particular `A` has no unital zero-dimensional `C(Y)` on which extreme traces are atomless, so
    no Cantor Cartan subalgebra of that kind (`zero-dimensional-atomless-diagonal-divides-unit`).
  - Heuristically, in (sub)homogeneous blocks of size `n` over `d`-dimensional spectra this needs
    `d ≳ ε_0² n²`: multiplicity `ε_0 n` is a stratum of codimension about `ε_0² n²`.
- **No projection certificate.** Its tracial ultrapower compares projections by
  limit traces in every matrix size
  (`strict-comparison-compares-ultrapower-projections`, reviewer PASS). So
  Villadsen Euler-class gaps and Thom–Porteous degeneracy loci cannot certify it.
  The obstruction must be an existence gap.
- **Class exclusions.**
  - Not AH (`simple-ah-strict-comparison-is-z-stable`).
  - With tracially locally finite nuclear dimension, stable rank at least 2: stable
    rank one gives uniform Gamma (Vaccaro, arXiv:2604.24682v2, Theorem B, as recorded
    on `research/artifacts/tw-support-gap-crux-2026-09-12.md`).
  - Not an ASH algebra of subquadratic dimension growth (arXiv:2607.23817, as
    recorded in `research/artifacts/ex-open-status-2026-09-12.md`; not re-read by this
    lane).

## Attempts

- **Product towers with characteristic classes (heuristic).** Let the unit bundle
  over `Π_{i≤m} S²` carry coordinate Hopf summands.
  - The mod-`ℓ` Frobenius count (`stw27-coordinate-euler-slack-obstructs-compact-dividers`)
    makes an `ℓ`-division with defect rank `ρ` impossible once more than `ρ` twisted
    coordinates are left unpinned.
  - Confinement pinning `cN` coordinates at defect `δ` needs about `cN` twisted
    coordinates against a unit rank `R` with `δR ≲ cN`. So the dimension-to-rank ratio
    stays bounded below at every precision.
  - In homogeneous blocks that ratio is what breaks comparison (Villadsen, Toms), and
    AH witnesses are excluded anyway. Linear pinning from finite-stage topology needs
    a mechanism that keeps comparison while dimension is comparable to rank. None is
    known; `ash-strict-comparison-rank-gap-algebra-exists` records the same tension.
- **Tensor towers.** For `⊗_k End(W_k)` over `Π_k Y_k`, divisions pin only as many
  coordinates as the tail ranks require, logarithmically many in `N` when ranks grow
  geometrically. These algebras are not simple. Lane `ex2-tw-unsplittable-tails` owns
  `some-tensor-tower-has-unsplittable-tails`.
- **Simple upgrade of the Pauli tower (analysis, not proved).**
  - **Where its rigidity comes from.** The Pauli tower has rigidity at `ε_0 = 1` (every self-adjoint
    element is somewhere scalar). The source is the top Stiefel–Whitney class of the traceless part of
    a twisted `M_{2^m}`-bundle over a base of dimension `4^m − 1`: the quadratic regime of the rigidity
    count above. It is Bauer because it uses a single coordinate chain, and it is not simple.
  - **Simplicity.** Mixing connecting maps (point evaluations, several coordinate copies) add trivial
    summands to the traceless bundle, which kills the top class. What would have to survive is an
    `ε_0`-heavy eigenvalue. Its forcing class is a Porteous-type class of the multiplicity-`ε_0 n`
    stratum in a twisted bundle, in degree about `ε_0² n²`. Not computed.
  - **Multiplicity must be twisted.** Any flat trivial factor kills rigidity. A unital `M_t` in `A`, or a
    block `B ⊗ M_t` with trivial `M_t`, contains `1 ⊗ diag(1, …, t)`, whose atoms have mass `≤ 1/t`.
    - **Point evaluations.** By period–index, a constant block `a(x)` embeds only after tensoring with
      a full twisted factor of the same Dixmier–Douady class. To keep the point-evaluation weight
      summable, the main block must be repeated, and every repetition factor must itself be twisted,
      all under one projective cocycle.
    - **Open.** Whether such towers can be simple, Bauer and rigid is not known.
  - **No global block decompositions (proved, elementary).** Suppose infinitely many connecting maps are
    diagonal, `φ(a)(z) = diag(a(π_1 z) ⊗ 1, …, a(π_r z) ⊗ 1)` with globally defined eigenvalue maps.
    - The block identities are projections of constant trace. They commute with the images of earlier
      block projections, so products give constant traces `ρ_k → 0`. A separate point-evaluation block
      has trace `ρ_m → 0` by itself.
    - Under strict comparison, ultrapower comparison
      (`strict-comparison-compares-ultrapower-projections`) gives `⌊1/ρ⌋` orthogonal equivalent copies
      of a projection of constant trace `ρ`. That is an order zero `M_{⌊1/ρ⌋}` with defect at most `ρ`.
      Items 2 ⟹ 1 of `strict-comparison-unit-divisibility-equivalences` then divide the unit.
    - So a simple witness cannot get simplicity from point-evaluation blocks or other global block
      splittings. Its eigenvalue blocks must be permuted by monodromy (covering-type connecting maps),
      with no global block projection. The Pauli tower has no nontrivial projections at all.
  - **Strict comparison.** At base dimension about `ε_0² n²`, general position gives a comparison radius
    of order `d/n`, which is useless. A witness needs a comparison mechanism specific to twisted blocks.
    One hope: index restrictions remove the small projections that Villadsen-type certificates use.
    Nothing is proved.
- **Doubling versus Bauer.** Toms-style propagation uses two independent copies of
  the old base, which averages point traces and destroys closedness of the extreme
  boundary (`research/artifacts/tw-hilbert-cube-projection-invariant-2026-09-12.md`,
  Section 3). A witness needs an obstruction that propagates without averaging.
