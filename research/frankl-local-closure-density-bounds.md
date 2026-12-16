---
rg: 2
id: frankl-local-closure-density-bounds
kind: claim
title: Families closed under unions up to distance R with every element rare can have density of order 3^(-R/2)/R in arbitrarily large dimension
---
Definition. As in frankl-local-union-closure-barrier, a family F of subsets of [n] is R-locally union-closed if A ∪ B is in F for all A, B in F with |A Δ B| <= R. Call F rare if every element of [n] lies in at least one but in fewer than half of the members of F. Let theta_R be the limsup, as n goes to infinity, of the largest density |F|/2^n of a rare R-locally union-closed family of subsets of [n].

Statement.
(a) If F is a rare R-locally union-closed family of subsets of [n] with ∅ in F and |F| >= 2, then theta_R >= (|F| - 1)/(2^n - 1).
(b) theta_R >= (3·2^R - 2)/(2^(2R+1) - 1) for every R >= 2. For R = 3 this is 22/127 = 0.173...
(c) theta_R >= 2·3^(-3q)/(4q+1) for every R >= 1, with q = ⌈(R+1)/6⌉.

Meaning. This sharpens frankl-local-union-closure-barrier, whose bound 1/(2^R - 1) is smaller for every R >= 3; for R = 3 it is 1/7. The external shadow bound and the counting identity for dense families need closure up to distance 3 only. So by (b), an argument that takes nothing else from union-closure cannot go below density 22/127 in large dimension. This does not cover arguments that also add a one-element member to arbitrary members, since the families in (b) are not closed under that. But take F = {∅, {1,2}, {3,4}}, which is rare and 3-locally union-closed. Neither F nor any family that the proof of (a) makes from it has a one-element member, so all of them are closed under adding one. By (a) their densities tend to 2/15, so an argument that uses this step too cannot go below 2/15 in large dimension. By (c), an argument that uses unions up to distance R only cannot treat all families of density at least delta if delta is below a bound of order 3^(-R/2)/R.

The exact value of theta_3 was not continued here. Known: theta_3 >= 22/127 by (b), and theta_3 <= 17/48 if Theorem 2 of C. D. Long (https://hexagonmath.org/2612.01185, unrefereed) is correct.

No upper bound for theta_R better than the trivial consequences of frankl-local-union-closure-barrier (b) is proved here. If F is union-closed and rare with ∅ in F and |F| >= 2, then (a) applies for every R. So a proof that theta_R tends to 0 would prove Frankl's conjecture.
