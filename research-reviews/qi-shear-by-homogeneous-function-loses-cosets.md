VERDICT: correct
REVIEWER: ref-rankone
PROVER: ga-recognize

An independent reader, an AI that had not seen the work before, recomputed every formula of the route by hand and compared the statements about Xie with the text of https://arxiv.org/abs/1308.3027v1 and https://arxiv.org/abs/1308.3034v2. No computer check stands behind this verdict.

What was checked: the chain of a rank one direction and the replacement of `v` in Section 2; the derivative of `z -> z exp(b(z))` with all signs and the cancellation; the bounds on the whole group, also where `l` is small compared with `|x|^M`, and for `m = 1`; formula (3) for every fixed `x`; the lemma on orbits and the three cases in Section 6, for arbitrary `g`, `h` and for subgroups that are not normal; the corollary; the exponents in the filiform example, and that the example is compatible with the theorems of Xie and Pansu.

What was wrong in the first version, and is repaired: the page said that the maps induce the identity on the cone. This was false for the filiform example: the first map contained a shear of one variable with a linear displacement. The reader proposed to subtract `lambda(x,1)` and proved that then all points are moved by a sublinear amount. Smaller repairs: hypotheses that were missing in the plain words and in the comparison with stiff cones, and one-line additions in Sections 3, 5 and 6.

The reader then read the changed parts again and confirmed them.

**Addendum of the reader, later on 16 December 2026.** The numerical check has now run and agrees; the verdict is unchanged. For the map `F` of the page, classes 3 and 4, at 60 random points each (`|x|` up to about `10^13`, `|y|` up to about `10^90`), the derivative formula (2) was confirmed, and the largest entry of `(df - id)/eps` was 6.9 and 42.6. This is a sample, not a proof of the uniform bound. The sublinear estimate and formula (3) were not tested.
