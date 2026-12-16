---
rg: 2
id: auslander-reiten-conjecture-fails
kind: claim
title: "Some finite-dimensional algebra has a non-projective module M with no extensions of positive degree by M or by the algebra (OpenAI)"
distinct_from:
  tachikawa-second-conjecture-fails: "that is a counterexample over a symmetric algebra, which refutes this conjecture as well; the algebra here is triangular with eight simple modules and is not self-injective."
  auslander-conjecture-affine-crystallographic-groups: "that is a conjecture of Louis Auslander on groups of affine maps; this one is about modules over algebras."
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*An explicit counterexample to the Auslander-Reiten conjecture*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/An-explicit-counterexample-to-the-Auslander-Reiten-conjecture-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** Let `k = F_2(q, H_1, H_2)` be the field of rational functions in three variables. There are a finite-dimensional `k`-algebra `Λ` and a finite-dimensional `Λ`-module `Z` that is not projective, such that `Ext^i(Z, Z) = Ext^i(Z, Λ) = 0` for
all `i >= 1`. The module is Gorenstein-projective. All this remains true after every extension of the field `k`.

**The question it answers.** The conjecture of Auslander and Reiten for Artin algebras: a finitely generated module without positive self-extensions and without positive extensions by the algebra is projective.

**What it gives us.** Over a finite-dimensional algebra one cannot test projectivity of a module by its self-extensions. For the group algebra of a finite group over a field and finitely generated modules one still can: there the rate of growth of the dimension of `Ext^i(M, M)` is the complexity of `M`,
which is zero only for projective modules. So no group algebra of a finite group is such an example.

**What it leaves open.** The conjecture for commutative rings; the paper says so.
