---
rg: 2
id: amenable-quotient-preserves-metric-approximability
kind: claim
title: Amenable quotients preserve four metric approximation classes
distinct_from:
  sofic-semidirect-product-closure-fails: that refutes closure for arbitrary sofic kernels and quotients; this theorem imposes amenability on the quotient, not on the kernel.
  ascending-hnn-cannot-create-nonhyperlinearity: that treats one hyperlinear mapping-torus class; this treats arbitrary extensions and all four metric classes.
  weakly-sofic-not-sofic: that separates two approximation classes; this is a permanence theorem internal to each class.
---

Let

```text
1 -> N -> G -> A -> 1
```

be an exact sequence of groups with `A` amenable. For each of the following
properties, independently,

```text
weakly sofic,
sofic,
K-linear sofic (for any fixed field K),
hyperlinear,
```

if `N` has the property, then `G` has the same property.

The direction of the hypothesis is essential. An amenable normal subgroup
with merely sofic quotient does not suffice for soficity: the nonsofic wreath
products of Kun and Thom (preprint, arXiv:2608.06222) have abelian kernel and
residually finite quotient. That example is about soficity only.

**ESTABLISHED 2026-08-31** by
[[brude-sasyk-amenable-quotient-permanence]].

**Source of the linear clause (corrected 2026-12-15).** For linear soficity Brude and Sasyk use a uniform
constant from Arzhantseva--Paunescu, arXiv:1212.6780, Proposition 5.13, which is stated and proved over `C`
only. For other fields the clause now rests on
[[amenable-quotients-preserve-linear-soficity-every-field]], which has its own proof for every field. The
other three clauses rest on Brude and Sasyk as before.

**In Lean.** The hyperlinear clause and the sofic clause are proved in Lean without extra hypotheses, also for uncountable groups:
`GroupApproximation.isHyperlinear_of_isAmenable_quotient` in `GroupApproximation/Sofic/HyperlinearExtensions.lean` and
`isSofic_of_isSofic_of_isAmenable_quotient` in `GroupApproximation/Sofic/SoficByAmenablePermanence.lean`. The weakly sofic and the linear
sofic clauses are not proved in Lean and rest on their written sources.

**A form without normality, in Lean.** Let `H` be a subgroup of `G`, normal or not, that is *co-amenable*: for every finite `T` in `G` and
every `delta > 0` there is a nonempty finite set of cosets in `G/H` of which each `g` in `T` moves out at most a proportion `delta`. If `H`
is hyperlinear, so is `G`, and if `H` is sofic, so is `G` (`isHyperlinear_of_isCoamenable` and `isSofic_of_isCoamenable` in
`GroupApproximation/Sofic/CoamenablePermanence.lean`). A normal subgroup is co-amenable exactly when the quotient is amenable
(`isCoamenable_iff_isAmenable_quotient`). We did not search whether the co-amenable form is known.
