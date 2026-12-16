---
rg: 2
id: fg-mif-group-that-is-not-a-selfless-group
kind: claim
title: "Some finitely generated mixed identity free group is not a selfless group (Lodha)"
---

**REPORTED, not refereed (2026-12-16).** This is a theorem of the authors named here and not a result of this repository: Yash Lodha, [*Finitely generated groups with arbitrarily fast MIF growth*](https://arxiv.org/abs/2611.21886), arXiv 2611.21886v1, 16 November 2026, Theorem 1.1 and Corollary 1.2.

**Statement.** A group `G` is mixed identity free (MIF) if for every `w(x) ≠ 1` in `G * <x>` there is a `g` in `G` with `w(g) ≠ 1`. The MIF growth function says how long such a `g` has to be, at most, for words `w` of length at most `n`.
1. For every function `f` from the natural numbers to themselves there is a finitely generated MIF group whose MIF growth function is eventually larger than `f`. The group can be chosen with two generators and highly transitive.
2. So there are finitely generated MIF groups that are not selfless.

**The question it answers.** Question 3.3 of Bradford and Sisto, as cited in the paper: is every finitely generated MIF group selfless? No.

**What it gives us.** *Selfless* means here the property of the group: homomorphisms from `G * Z` to `G` that fix `G`, are injective on large balls and stretch them only subexponentially. This is the notion behind `agkp-acylindrically-hyperbolic-rd-groups-selfless`. So the way from MIF to a selfless C*-algebra through selfless groups does not work for all MIF groups. The paper says nothing about whether the reduced C*-algebras of its groups are selfless, so it does not decide `stw99-problem-xci-cstar-simple-selfless`.
