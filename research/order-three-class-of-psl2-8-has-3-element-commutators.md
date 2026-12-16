---
rg: 2
id: order-three-class-of-psl2-8-has-3-element-commutators
kind: claim
title: "In PSL_2(8) every commutator of two elements of order three has order 1 or 9 (Mongo)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Ivan Samuil Nnuga Mongo, [*On four problems from the Kourovka Notebook: spectra, periodic automorphism groups, commutators, and operator simplicity*](https://arxiv.org/abs/2611.18465), arXiv 2611.18465v1, 13 November 2026, Theorem 1.3.

**Statement.** Let `C` be the conjugacy class of the elements of order three in the simple group `PSL_2(8)`. For all `c, d` in `C` the commutator of `c` and `d` has order 1 or 9.

**The question it answers.** So for `p = 3` all commutators of elements of a class of `p`-elements can be `p`-elements although the group has no nontrivial normal `p`-subgroup. By the paper this contradicts the assertion of Problem 18.65 of the Kourovka Notebook as it is written there, for primes other than 5; the paper points to related conjectures of Guralnick and Malle.

**What it gives us.** The proof is short: in characteristic two the trace `t` of the commutator is `s^2 + s` for an `s` in the field with 8 elements, so `t = 0` or `t^3 + t = 1`. In the first case the two elements commute; in the second the cube of an eigenvalue has order three. No page here uses it yet.
