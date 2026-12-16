---
rg: 2
id: stw99-problem-xxxiii-dynamical-comparison
kind: claim
title: All free minimal amenable actions have dynamical comparison (STW Problem XXXIII)
root: true
distinct_from:
  stw99-problem-xviii-toms-winter-conjecture: that is comparison for C*-algebras where counterexamples exist (Villadsen); this is its dynamical analogue where NO counterexample is known, the status reversal STW tabulate against uniform property Gamma.
artifacts:
  - research/artifacts/stw99-dynamics-cluster-2026-08-30.md
---

**Note, 2026-12-16.** A large part has the answer yes, by Glasner and Liu (`zero-dimensional-amenable-actions-have-comparison`), *Comparison and almost finiteness for actions of amenable groups*, [arXiv 2609.23702](https://arxiv.org/abs/2609.23702), version 3 of 4 December 2026. Every action of a countably infinite amenable group on a zero-dimensional compact space has dynamical comparison (Theorem A). Every free action of such a group on a finite-dimensional compact metrizable space is almost finite (Theorem E), so it has comparison by the theorem of Kerr and Szabó quoted below. We read the statements, not the proofs. For amenable actions of groups that are not amenable the answer is yes if the space is a Cantor space, by a preprint of Elek and Timár (`minimal-amenable-cantor-systems-almost-finite-or-not`). Open are, for amenable groups, infinite-dimensional spaces in general, and, for groups that are not amenable, spaces other than Cantor spaces in general; for the classes of such groups named below the answer is known on every compact metrizable space. **One sentence below is out of date:** comparison can fail for minimal actions in general. Boldrini and Prasad ([arXiv 2607.01896](https://arxiv.org/abs/2607.01896)) have a topologically free minimal action of the free group of infinite rank on the Cantor space without it. Their abstract does not call the action free or amenable, so it does not answer this problem. What follows was written before we knew this.

**Problem XXXIII of Schafhauser--Tikuisis--White, arXiv:2506.10902.**
Do all free minimal amenable actions of countable discrete groups on
compact metrisable spaces have dynamical comparison (`μ(U) < μ(V)` for
all invariant probability measures forces `U ≾ V` by equivariant open
covers)?  Kranz: no counterexample is known even for arbitrary actions
of discrete groups on compact spaces.

Known: polynomial growth (Naryshkin), and the paradoxical-tower classes
of GGKN on the non-amenable side; Kerr--Szabo: comparison + small
boundary property ⟺ almost finiteness for free actions of amenable
groups.

## Attempts

* STW's table records the striking duality with the C*-side: strict
  comparison FAILS in examples while uniform Γ was conjectured
  automatic; dynamically, comparison is conjectured automatic while
  relative Γ (= SBP) FAILS in examples (Lindenstrauss--Weiss).  The
  2026 Toms counterexample broke the C*-Γ half of this table; the
  dynamical comparison half is now the last "always holds?" cell, and
  the Toms mechanism (Schubert-calculus obstructions in the
  ALGEBRA) has no dynamical carrier: subsets of `X` have no
  characteristic classes, which is precisely why no obstruction
  candidate exists.  A refutation would need a dynamical invariant
  playing the Chern-class role for open sets — nothing in the
  literature does this; a proof needs tilings beyond subexponential
  growth.  This asymmetry (no known obstruction THEORY, not just no
  known example) is the recorded reason STW and Kerr--Szabo expect a
  positive answer.
* Downstream: `stw99-xxxiii-implies-xxxii` closes both halves of the
  crossed-product problem; with the small boundary property it also
  answers the amenable half of the classification challenge XXXIV.
