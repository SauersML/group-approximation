---
rg: 2
id: cprime-one-sixth-presentations-are-hyperlinear
kind: claim
title: Finite classical C'(1/6) presentations are hyperlinear
distinct_from:
  random-relator-net-killing-criterion: that is a probabilistic sufficient condition for killing all separated HS microstates; this is a no-go saying one natural short-ball preservation certificate can never satisfy that condition for a genuine presentation.
artifacts:
  - research/artifacts/random-relator-density-repair-2026-08-18.md
---

Let

```text
G = F_k / <<R>>
```

be given by a finite symmetrized classical `C'(1/6)` presentation.  Then `G`
is hyperlinear.

The reason is structural, not probabilistic.  By Wise, *Cubulating small
cancellation groups*, GAFA 14 (2004), `G` acts properly and cocompactly on a
CAT(0) cube complex.  Classical finite `C'(1/6)` gives word-hyperbolicity.  A
hyperbolic group with such an action is virtually special (Agol, *The virtual
Haken conjecture*, Doc. Math. 18 (2013)); in particular it is linear and
residually finite.  Residual finiteness implies soficity, and soficity implies
hyperlinearity.

**Relators that are proper powers.**  Relators that are proper powers are
allowed; https://arxiv.org/abs/1812.09588, Section 1, reads Wise's theorem in
this way, since it counts the groups `<S | w^n>` with `n >= 6` among those
covered.  We have not seen the text of Wise's paper.  If no relator is a proper
power, this point does not arise.

**2026-12-16: the reason was corrected, the statement was not changed.**  Until
today this page took the cube complex from Martin and Steenbock,
https://arxiv.org/abs/1409.3678, for quotients of the free product
`Z * ... * Z`.  Their condition `C'(1/6)` measures length in the free product,
where every power of a generator has length 1.  A presentation can satisfy the
classical condition and not theirs.  For example, let `r` be the product of
`(ab)^5`, `a^20 b^21 a^22 b^23 a^24 b^25 a^26 b^27`, `(ab)^5` and
`a^28 b^29 a^30 b^31 a^32 b^33 a^34 b^35`.  The word `r` has 460 letters and
its longest piece, `a^32 b^33`, has 65, so `<a, b | r>` is classical `C'(1/6)`.  In the
free product `r` has length 36, and the piece `(ab)^5` has length 10.  Noticed
by ga-reduced.  The attached artifact of 2026-08-18 still gives the old reason.

Thus any attempted nonhyperlinear construction that finishes by certifying
its finite relator set with classical `C'(1/6)` has certified the opposite of
its desired conclusion.
