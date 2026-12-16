---
rg: 2
id: four-yes-no-questions-do-not-need-infinity
kind: claim
title: With four yes/no questions infinite entanglement is never better than finite entanglement
distinct_from:
  infinity-needs-4-to-214-yes-no-questions: that gives the bounds 4 and 214 for the smallest number of questions; this raises the 4 to 5.
  tree-coupled-yes-no-games-do-not-need-infinity: that settles the four-question games with nonzero couplings in which two of three products agree; this is about all of them.
---

**Proved** by M. Gao, T. Yu and L. Zhi, *Separating quantum models in the synchronous Tsirelson problem*, arXiv:2612.09484 (6 December 2026), Theorem 3.1. An earlier version of this page called the question open; the searches for it had missed the paper. The first open case is now `five-yes-no-questions-do-not-need-infinity`. For correlation sets without the word synchronous, four questions with two answers are still open (Section 5 of the paper).

## Statement

For all real numbers `b_1, ..., b_4` and `r_ij` (`1 ≤ i < j ≤ 4`), all symmetries `X_1, ..., X_4` in a von Neumann algebra with a faithful normal tracial state `τ`, and all `ε > 0` there are a size `d` and symmetries `X'_1, ..., X'_4` in `M_d` with

    Σ b_i tr(X'_i) + Σ r_ij tr(X'_iX'_j)  ≥  Σ b_i τ(X_i) + Σ r_ij τ(X_iX_j) - ε.

In the words of `yes-no-games-tame-graphs-are-minor-closed`: the complete graph `K_4` is tame.

## A special case with a different proof

If a coupling is 0, or if two of the products `r_12r_34`, `r_13r_24`, `r_14r_23` are equal, the statement also follows from `yes-no-games-tame-graphs-are-minor-closed` and `tree-coupled-yes-no-games-do-not-need-infinity`. The first of these gives a formula for the value.
