# Four-manifolds with one fixed fundamental group and simplicial volumes tending to zero

**What was known, and what is new.** Simplicial volumes of closed oriented 4-manifolds come as close to zero as you like, and are even dense in the positive real numbers, *if the fundamental group may change from manifold to manifold*: N. Heuer and C. Löh, [arXiv 1904.04539](https://arxiv.org/abs/1904.04539), Theorem A. New here is only that one fixed group is enough. Many other groups do have a gap at zero.

**Statement.** There is one finitely presented group P such that for every ε > 0 there is a closed oriented connected 4-manifold N with fundamental group P and simplicial volume 0 < ‖N‖ < ε. We can take

P = ⟨ SL_2(ℤ[1/2]), s | s g s⁻¹ = g² ⟩ × π_1(surface of genus two), where g is the matrix with rows (0, −1) and (1, 1/2).

The *simplicial volume* ‖N‖ is the infimum of the total weight of singular simplices, with real coefficients, that is needed to build the fundamental class of N. It depends only on the homotopy type of N. For a hyperbolic manifold it is the volume times a constant. Hyperbolic 4-manifolds cannot have small volume, because their volume is a fixed multiple of the Euler characteristic. So the manifolds N of small simplicial volume are not hyperbolic, although their simplicial volume is not zero.

![Dots of a lattice near a red line of irrational slope. The line misses every dot except 0, but it passes as close as we like to some of them.](../output/figures/small-simplicial-volume.svg)

**Why it is true, in one picture.** Let G be the first factor of P. Up to torsion, the closed surfaces that are mapped to G give a lattice in the plane H_2(G; ℝ). The ℓ¹-seminorm of a class is a constant times its distance from one line, the red line. The slope of this line comes from the angle by which g rotates the plane ℝ², in suitable coordinates. This angle is arccos(1/4), up to sign, and it is not a rational multiple of π. So the line meets the lattice only in 0, but it comes as close as we like to other lattice points. Such a surface class has a very small seminorm that is not zero. Its product with the surface of genus two is a class of degree four, and a theorem of Heuer and Löh turns it into a 4-manifold with fundamental group P whose simplicial volume is as small, up to a bounded factor.

*About the picture.* It is drawn with the slope for 3 · arccos(1/4)/π = 1.2587…, as if the Euler class took the value 1 on one of the two basis classes. We did not compute this value, so the true picture may differ from it by a linear map with rational coefficients. The numbers are the values |a + 1.2587 b|, so the seminorm up to a constant: 0.259 at (−1, 1) and 0.035 at (−5, 4). The dot (−34, 27), far outside the picture, has 0.015.

**What was known.** N. Heuer and C. Löh ([arXiv 1904.04539](https://arxiv.org/abs/1904.04539)) showed that the simplicial volumes of all closed oriented 4-manifolds are dense in the positive real numbers. There the fundamental group changes with the manifold. C. Löh ([arXiv 2205.14877](https://arxiv.org/abs/2205.14877), Question 1.2) asked whether there is a gap at zero if the group is fixed. For many groups there is one, for example for hyperbolic groups. For P there is none, and in the same way for a group in every dimension d ≥ 4. In dimensions up to three there is always a gap.

**Proof and sources.** `simplicial-volumes-of-one-group-accumulate-at-zero`, with the proof on its own page, the theorems that it uses, and what we searched. We found no earlier answer.
