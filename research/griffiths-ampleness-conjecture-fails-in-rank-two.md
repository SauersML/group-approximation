---
rg: 2
id: griffiths-ampleness-conjecture-fails-in-rank-two
kind: claim
title: "On the product of two projective lines there are ample rank-two bundles without a smooth Hermitian metric of Griffiths-positive curvature (OpenAI)"
---
**ESTABLISHED (literature import)** by `griffiths-ampleness-fails-in-rank-two-via-openai`. The theorem is due to
OpenAI, [*Ample rank-two bundles on the quadric surface without Griffiths-positive metrics*](https://github.com/openai/math/tree/main/preprints/ample-rank-two-bundles-on-the-quadric-surface-without-griffiths-positive-metrics-September-24-2026), 24 September 2026.

That the conjecture of Griffiths fails was stated two days earlier, with another example, in a preprint of Du and Xie; see the history.

**In plain words.** For a line bundle on a smooth complex projective variety, being positive in the sense of algebra and being positively curved for some metric are the same thing. Griffiths asked whether this is also so for bundles of higher rank. It is not, already for rank two on one of the simplest surfaces.

**Statement.** Let `S` be the product of two complex projective lines, and `f_m: S -> S` the map that raises the homogeneous coordinates of both factors to the `m`-th power. There is an algebraic vector bundle `G` of rank two on `S` such that:
1. for every `m >= 1` the bundle `E_m = f_m^* G (1, 1)`, the pullback of `G` tensored with `O(1, 1)`, is ample;
2. for all large `m` there is no smooth Hermitian metric on `E_m` whose Chern curvature is positive in the sense of Griffiths, that is, on all pairs of a tangent vector and a vector of the bundle that are not zero.

**History, as told in the paper.** A metric with such curvature implies ampleness; the converse is the conjecture. It is true for line bundles, and on curves for all ranks (Umemura; Campana and Flenner). Berndtsson showed that `E` tensored with its determinant has positive curvature if `E` is ample. Two days before the date of this paper, Du and Xie posted a preprint
(arXiv:2609.26504, 22 September 2026) that states a rank-two example on the product of an elliptic curve with itself, even without a metric of semipositive curvature. Liu and Wan (arXiv:2609.37309, 29 September 2026) state that there are examples of rank two on every Hirzebruch surface, also on the product of two projective lines. OpenAI's paper, which has the date 24 September but describes this later preprint, calls it a different construction and says that it excludes more than its own theorem: also certain more general metrics (Finsler metrics), and already those of semipositive curvature.

**What it gives us.** No page here depends on it yet.

**Not said.** From which `m` on part 2 holds is not known: "The threshold" is "ineffective". We have not opened the two other preprints.
