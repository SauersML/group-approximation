---
rg: 2
id: stw99-problem-xxiii-rank-problem
kind: claim
title: All ranks occur in unital simple separable stably finite non-elementary C*-algebras (STW Problem XXIII, the Rank Problem)
root: true
refuted_by: [stw23-rank-problem-counterexample-exists]
artifacts:
  - research/artifacts/stw99-ranks-divisibility-cluster-2026-08-30.md
  - research/artifacts/stw18-23-26-finite-tracial-boundary-audit-2026-08-30.md
---

**Note, 2026-12-16.** Up to a uniform error `ε`, and for traces in place of quasitraces, all ranks occur in every unital simple non-elementary C\*-algebra (`ranks-are-dense-on-traces-of-simple-algebras`), by Hannes Thiel, [*Ranks of operators and pureness of C\*-algebras*](https://arxiv.org/abs/2610.06761), arXiv 2610.06761, 5 October 2026, Theorem A. So for exact algebras with strict comparison all ranks occur. Open: exact realisation in general. By `all-ranks-occur-iff-continuous-ranks-are-dense` it is enough to find approximants with *continuous* rank functions. What follows was written before we knew this.

**Problem XXIII of Schafhauser--Tikuisis--White, arXiv:2506.10902** (the
Rank Problem, first raised in talks of N. Brown, late 2000s).  For `A`
unital simple separable stably finite non-elementary and any lower
semicontinuous affine `f : QT(A) → (0,∞]`, is there a positive
`a ∈ A ⊗ K` with `d_τ(a) = f(τ)` for all quasitraces `τ`?

Known positive cases: stable rank one (Thiel, CMP 2020, Thm 8.11; APRT
Duke Thm 7.14 in the non-simple sr1 case), unique or finitely many
extremal quasitraces, `Z`-stable algebras (ERS Cor 6.8), and strict
comparison + quasitraces-are-traces + compact finite-dimensional
extremal trace boundary (Dadarlat--Toms).

The exact finite-extreme-trace cell is now an explicit established graph
node: `stw23-finite-extreme-trace-boundary-has-all-ranks` imports
Tikuisis--Toms rank surjectivity and uses exactness to identify quasitraces
with traces.  Unlike the stable-rank-one theorem, it assumes neither stable
rank one nor comparison.

## Attempts

* Any counterexample must have stable rank ≥ 2, infinitely many extremal
  quasitraces, and either fail strict comparison or carry a wild trace
  boundary — all known exotic algebras are already covered: Villadsen
  type I has sr1 (EHT) so Thiel applies despite the failure of strict
  comparison; type II has a unique trace.  There is currently no
  candidate on which the problem could fail.
  - **Correction (2026-09-12).** There is now a candidate.
    - Toms's 2026 simple AH algebra without uniform property Gamma
      (arXiv:2606.12188v2) has stable rank greater than one (Toms, via
      Vaccaro), the Poulsen simplex
      (`toms-doubling-ah-trace-simplex-is-poulsen`), no strict comparison
      and no Z-stability.
    - So no known positive cell applies. Its open instance is
      `toms-schubert-algebra-misses-a-rank`, routed into the negation root.
* **Exact passage reformulated (2026-09-12).**
  `all-ranks-occur-iff-continuous-ranks-are-dense`: all ranks occur iff the
  rank functions that are continuous on `QT(A)` are uniformly dense. So on AH
  algebras, where rank density is known, the problem is whether the
  approximants can be chosen continuous.
  - In doubling AH systems with connected spectra, every continuous rank
    built as an orthogonal sum of finite-stage pieces is constant
    (`doubling-ah-finite-stage-continuous-ranks-are-constant`).
  - So orthogonal-sum methods cannot decide the candidate above.
* **Rank density plus small joins (2026-09-12).**
  `rank-density-and-small-joins-give-all-ranks`: uniform density of ranks plus
  upward directedness of Thiel's sets `L'_f` gives all ranks, through the
  maximal soft class `sup L'_f`. No (O6+), weak cancellation or comparison is
  used, and strict comparison supplies the joins.
  - All AH algebras have rank density.
  - Toms's no-Gamma AH algebra has rank density but no small joins
    (`toms-schubert-algebra-has-no-small-joins`): a Thom--Porteous pair of
    constant rank `t` has no common upper bound of rank below `2(1 - eta) t`
    everywhere.
  - So the candidate lies exactly outside this cell.
* `stw23-skew-product-diffuse-fibres-have-all-ranks` gives a direct new
  many-trace class.  For a free minimal central dynamical coordinate and a
  unique-trace exact fibre containing one Lebesgue-distributed positive
  contraction, arbitrary affine ranks are lifted to positive orbit averages
  and encoded by spectral cuts.  The invariant-measure simplex can be wild;
  no boundary-dimension hypothesis enters.
* Downstream leverage: all ranks occurring implies all ranks almost
  occurring (continuous affine maps are lsc), and strict comparison plus
  almost-occurrence IS pureness (STW Prop `prop:cu-regular`,
  (7) ⟺ (5)), so this problem implies part (1) of
  `stw99-problem-xxvii-comparison-vs-divisibility`; through the
  `stw99-xxvi-xxvii-imply-xviii` wiring, the Rank Problem plus Winter's
  question XXVI would settle the Toms--Winter conjecture.
* **Negation root and one known feeder (2026-09-11).**
  `stw23-rank-problem-counterexample-exists` is the negation of this problem.
  By Lin's theorem (`strict-comparison-rank-surjectivity-forces-sr1`), a
  strict-comparison algebra that is not K1-injective has a non-surjective rank
  map, so it would refute this problem
  (`stw23-counterexample-from-stw18-k1-witness`). That shared prerequisite,
  `stw18-k1-witness-strict-comparison-not-k1-injective`, is open with no
  candidate.
* The hard region is a selection problem of the same type as in
  `stw99-problem-xix-uniform-gamma-stably-finite-nuclear`: realizing a
  prescribed rank function fibrewise is easy in each tracial GNS factor;
  making one global element hit it simultaneously across a wild simplex
  is where every partition-of-unity argument needs finite-dimensional
  boundary.
