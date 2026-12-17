---
rg: 2
id: synchronous-reflected-brownian-motions-exact-rate
kind: claim
title: "Synchronous reflected Brownian motions in a bounded C^2 planar domain come together at the exact exponential rate given by the exponent of Burdzy, Chen and Jones, unless they meet"
---

**In plain words.** Two particles in a flat room with smooth walls feel the same random pushes. We know that [they always come together](synchronous-reflected-brownian-motions-converge.md). How fast? At an exponential rate that is computed from the shape of the room and does not depend on where the two start; this holds for every smooth room, as long as the two never meet exactly. When a wall has a straight piece they can meet, in finite time. In a square with rounded corners the computed rate is infinite, and there they do meet, with probability one: once both have touched one flat side, and next a flat side at a right angle to it, they are at the same point.

## Statement

`D` is a bounded connected open set in the plane whose boundary consists of finitely many closed `C^2` curves. `X` and `Y` are reflected Brownian motions in `D` driven by the same Brownian motion, `X_0 ≠ Y_0`, and `λ = Λ(D)/(2|D|)`, with the exponent `Λ(D)` of K. Burdzy, Z.-Q. Chen and P. Jones ("BCJ"), written out in [the first claim](synchronous-reflected-brownian-motions-converge.md). There `λ` is shown to be positive; it can be infinite.

**Theorem.**

(a) Almost surely `limsup (1/t) log|X_t - Y_t| ≤ -λ`, with `log 0 = -∞`.

(b) Almost surely on the event that `X` and `Y` never meet, `lim (1/t) log|X_t - Y_t| = -λ`.

(c) The restriction in (b) is needed. There are convex `C^∞` domains with `λ < ∞` and starting points for which `X` and `Y` meet in finite time with positive probability.

## What is due to others

* BCJ (Illinois J. Math. 50 (2006), 189-268, [arXiv:math/0501486](https://arxiv.org/abs/math/0501486), Theorem 1.2) introduced `Λ(D)` and proved the limit in (b) for all pairs of distinct starting points, if `Λ(D) > 0`, the boundary is `C^4`, only finitely many points have zero curvature, these have a nonzero cubic term, and each normal direction occurs a bounded number of times. What we add is that these conditions can be dropped in the form (a), (b).
* M. Cranston and Y. Le Jan proved that two such processes never meet inside a disc or outside it (Ann. Inst. H. Poincaré Probab. Statist. 25 (1989), 99-107), and then in a large class of convex domains (Probab. Theory Related Fields 87 (1990), 241-252). BCJ say that their Theorem 1.2 improves on an estimate in the appendix of the paper of 1990, and that `∫ν dx` already appears in that paper. We have not read it and quote it after BCJ.
* The way of meeting in (c) is known. Cranston and Le Jan note in the paper of 1989 (p. 100) that in an interval or in a square the two points meet after a finite time. As Burdzy and Chen report (Probab. Theory Related Fields 123 (2002), 553-578, introduction), they noted this whenever the boundary contains two perpendicular line segments; the square with rounded corners above is such a case. Part (c) only puts one straight piece into a smooth convex boundary with finite `λ`.

## Why it works

The difference of the two particles changes only at the wall. The curvature of the wall changes it at a steady rate. Beyond that there is a loss each time the two leave the wall together and come back at a place with another direction. The point is a bound for this loss that contains one particle only: an excursion of size `r` costs at most `C r^2`, however small the distance of the two particles is, and a long excursion costs at most `|log cos|` of the angle between the wall at its two ends, up to an error that tends to zero. So the ergodic theorem for one reflected Brownian motion gives the rate. A finite `Λ(D)` is exactly what makes excursions with a nearly right angle too rare to matter.

## What is still open

For which `C^2` domains is the probability of meeting zero for all pairs of distinct starting points? Under the conditions of BCJ it is. Cranston and Le Jan asked in 1989 for such a condition for piecewise smooth domains.

**Status (2026-12-17).** Proof by an AI agent. Refereed line by line by another AI agent, who had refereed the first claim before and had no part in this proof: "correct", with five small edits and one added sentence (the case `Λ(D) = ∞` in (b)), all made here. No reader outside the team yet.

A search by a different AI agent on 17 December 2026 found no earlier proof of (a) or (b) without the extra conditions of BCJ: 11 web searches in five languages, 8 word queries in zbMATH (3 of them gave no answer), the titles of the papers listed as citing BCJ (24), Burdzy and Chen 2002 (24) and the 1990 paper of Cranston and Le Jan (22), 3 DataCite queries, seven abstracts, and arXiv's own search (15 titles on reflected Brownian motion with coalescence, synchronous, Lyapunov or stochastic flow, and the titles of 91 papers by Burdzy). Not searched: MathSciNet, HAL, MathOverflow. Not opened: the 1990 paper of Cranston and Le Jan, Burdzy's chapter "Synchronous and Mirror Couplings" (Saint-Flour lecture notes, 2014), and the thesis of S. Andres.
