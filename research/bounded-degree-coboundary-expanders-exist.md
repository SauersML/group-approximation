---
rg: 2
id: bounded-degree-coboundary-expanders-exist
kind: claim
title: "In every dimension at least three there are arbitrarily large complexes of bounded degree that are uniform coboundary expanders over the field with two elements (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Bounded-degree coboundary expanders in every dimension*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Bounded-degree-coboundary-expanders-in-every-dimension-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.1.

**Statement.** For every `d >= 3` there are constants `D` and `ε > 0` and finite connected pure `d`-dimensional simplicial complexes `X_m`, with a number of vertices that tends to infinity, such that each vertex lies in at most `D` faces of dimension `d`, and
`||δf|| >= ε dist(f, B^i(X_m))` for every `i < d` and every `i`-cochain `f` with values in `F_2`. Here `B^i` is the space of coboundaries for `i >= 1` and `B^0` is the space of constant functions. The norm of `f` is the probability that `f` is not zero on a random `i`-face of a random `d`-face (for `δf`: a random `(i+1)`-face), and the
distance is the norm of the difference. In particular `H^i(X_m; F_2) = 0` for
`0 < i < d`.

**The question it answers.** Gromov asked for bounded-degree complexes with such filling inequalities. In dimension two they were found by Chapman and Lubotzky. Bounded-degree complexes with a bound on the distance to cocycles only were known in all dimensions (Evra and Kaufman).

**What it gives us.** Quantitative vanishing of cohomology in many degrees is compatible with bounded degree. For the question whether an almost action of a group on a finite set is close to an action one needs an inequality of this kind in degree one with values in symmetric groups instead of `F_2`, and for almost representations with values in
unitary groups. This theorem does not give that. For coset complexes and suitable nonabelian coefficients degree-one inequalities are known (Kaufman, Oppenheim and Weinberger; Oppenheim and Valentiner-Branth). Compare
`hamming-cosystolic-misses-hs-magnitude`.
