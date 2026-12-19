---
rg: 2
id: elastic-fields-near-two-crossing-held-planes
kind: claim
title: "Open, with calculations: are elastic fields bounded near every compact subset of two planes that cross, for nearly incompressible materials too?"
artifacts: []
distinct_from:
  elastic-fields-stay-bounded-near-held-sets-in-surfaces: "That page proves boundedness for sets in one smooth surface. Here the set lies in two planes with a common line. Nothing is proved here but one lemma."
  flat-held-sets-never-lengthen-displacements: "That page is about sets in one plane."
---

**In short.** For compact subsets of one smooth surface, elastic fields are bounded for every elastic material (`elastic-fields-stay-bounded-near-held-sets-in-surfaces`). The next shape is two planes that cross. This page records what was calculated for it, one lemma that makes the task smaller, and what is missing. The work was stopped here so that others can go on from it.

**Status, 2026-12-18.** Open. There is no proof. The calculations were done by one AI agent and nobody has repeated them. The lemma is proved below; only its author has checked it. We made no separate search for earlier work on this shape.

## The question

`Lu = -Δu - α∇div u` in `R^3`, `κ = α/(α+2)`, `Φ` the fundamental matrix. `K` is the union of two planes that meet in a line at an angle `ω`. `S` is any compact subset of `K`.

*Is every solution of `Lu = f` with smooth `f` and `u = 0` on `S` bounded near `S`, for every `α >= 0`?*

What is known already:
- For `α <= 27.63347...`, that is `κ <= 0.932...`, the answer is yes for all held sets, by the method of V. Maz'ya and of G. Luo and V. Maz'ya (`elastic-fields-are-bounded-in-arbitrary-domains`). So only larger `α` is open.
- If the boundary is piecewise smooth, the answer is yes for every `α >= 0`: V. G. Maz'ya and B. A. Plamenevskii, 1983. Open are the irregular subsets: any outline, any holes, any dust of pieces.
- For all held sets together the answer is no for sufficiently large `α`: `elastic-fields-are-unbounded-for-large-alpha`. The sets there don't lie in finitely many planes.

It would be enough that the weighted form is strictly positive, as it is for one plane. For a force `F` on `K` with the field `V = Φ*F` and a point `z_0` on the common line:

`<F, Φ(·-z_0)V> >= c|V(z_0)|^2 + c∫|∇V|^2/|x-z_0| dx`, with `c > 0`.    (1)

## A lemma: (1) is needed only for points on the line

**Lemma.** *Let `K` be closed and `z_0` a point. Suppose (1) holds for all forces `F` on `K` whose support doesn't contain `z_0`. Let `S` be any closed subset of `K`; `z_0` may lie in `S`. Let `u = 0` on `S` and `Lu = 0` outside `S` in the ball `B(z_0,1)`, and let `M` be the `L^2` norm of `u` there. Then the mean of `|u|^2` over `B(z_0,d)` is at most `CM^2` for all `d < 1/8`, with `C` independent of `S`, `u` and `d`.*

*Proof.* Let `z_0 = 0` and `B_r = B(0,r)`. The energy of `u` in `B_{1/2}` is at most `CM^2`. Let `S_d` be `S` without the open ball `B_d`, and `u_d` the solution in `B_{1/2}` with `u_d = u` on the sphere and `u_d = 0` on `S_d`. As `u` is a competitor, the energy and the `L^2` norm of `u_d` are at most `CM` squared.

The point 0 isn't in `S_d`. So (1), used as in the proof for one surface, gives `|u_d(0)| <= CM` and energy at most `CdM^2` for `u_d` in `B_{2d}`. In `B_d` the field `u_d` is a solution, so in `B_{d/2}` it differs from its mean over `B_d` by at most `C(d^{-1}·energy)^{1/2} <= CM`. With the value at 0 and Poincaré's inequality the mean of `|u_d|^2` over `B_{2d}` is at most `CM^2`.

Let `v = u - u_d`. It is 0 on `S_d` and on the sphere, it is `-u_d` on `S ∩ B_d`, and `Lv = 0` outside `S`. Let `χ` be 1 on `B_d` and 0 outside `B_{2d}`. The field `-χu_d` has the same values, so the energy of `v` is at most `C(dM^2 + d^{-2}d^3M^2) = CdM^2`. By Sobolev's inequality the mean of `|v|^2` over `B_d` is at most `Cd^{-1}` times this energy, so at most `CM^2`. ∎

At a point at distance `d` from the line, `K` is flat in a ball of radius `cd`. There the result for one plane takes over. So for two crossing planes (1) is needed only for `z_0` on the common line, and there everything is invariant under dilation.

## What was calculated

*Long waves, `z_0` on the line.* Each plane was divided into cells between the radii 1 and 30, with one force vector for each cell and means over a grid of points in each cell. `ρ` is the largest value of `(1/2)|V(z_0)|^2/<F,ΦV>`. With the grids in the table the form was positive for `κ = 0, 0.3, 0.9, 1`:

| angle | cells in each plane | points in each cell | largest `ρ` |
|---|---|---|---|
| 30°, 45° | 7 x 12 | 9 x 9 | 0.78 |
| 90° | 9 x 16 | 4 x 4 and 6 x 6 | 0.72 |

*Short waves near the line, far from `z_0`.* There `Φ` is nearly the constant matrix `B = 1 + κzz^T`, with `z` the direction of the line, up to a factor. A condition necessary for (1) is that the symmetric part of `B` times the elastic operator is positive for forces `F(x)e^{ix_3}` on the two planes. The table has the smallest ratio to the form without weight:

| `κ` | one plane, exact | 90° | 45° | 30° |
|---|---|---|---|---|
| 0.3 | 0.9987 | 0.998 | 0.998 | 0.997 |
| 0.6 | 0.9917 | 0.981 | 0.980 | 0.977 |
| 0.9 | 0.9766 | 0.933 | 0.913 | 0.883 |
| 0.99 | 0.9704 | 0.908 | 0.857 | 0.784 |

The rows up to `κ = 0.9` are in the range where the answer is known. They serve as a control. The value for 90° at `κ = 0.99` doesn't change when the grid is refined. The values for 45° and 30° were not refined.

## What is missing

- *A proof of (1), for any angle.*
- *The middle frequencies.* Only the coarse grid of the first calculation covers them.
- *Angles below 30°.* For 15° and `κ >= 0.6` the grid of the second calculation was too coarse to give a result.
- *Three planes through one point,* and the corners of polyhedral sheets. The lemma applies there too, but (1) is needed at the corner as well, and nothing was calculated.

## What went wrong on the way

1. *Cells replaced by points.* The form came out negative even for `κ = 0.3`, where it is known to be positive for all sets. The method is useless here.
2. *Means over 4 x 4 points in each cell.* For 30° and `κ >= 0.9` this gave negative values. They disappear with 9 x 9 points. So keep a small `κ` as a control and refine before you believe a negative value.

## Paths

1. *90° by symmetry.* The reflections in the two planes keep the form when `z_0` is on the line. They split it into four parts. In each part the force on a plane is only parallel or only normal to it. After the Mellin transform in the distance to `z_0`, one coupling between the two planes is left. Show that it is smaller than the geometric mean of the two forms for one plane.
2. *High frequencies.* Away from the line the exact matrices for one plane decide. Near the line one needs a proof of the condition in the second table. For fields that don't change along the line, `B` commutes with the operator and the form is a sum of two energies. A compactness argument may then reach the other waves.
3. *Bounded frequencies by computer, with error bounds.* After path 2 only a bounded range of frequencies is left. For one angle and one `κ` this is a finite task. The limit `κ = 1` needs care, because the form without weight has a zero direction there.
4. *Small angles.* When the angle tends to 0, the two planes become a double sheet. Find out first whether (1) survives this limit. If it doesn't, the way ends at some angle, and that would be worth knowing before any proof.

## Sources

- V. G. Maz'ya and B. A. Plamenevskii, 1983, for piecewise smooth boundaries: the full reference is on `elastic-fields-stay-bounded-near-held-sets-in-surfaces`.
- G. Luo and V. Maz'ya, arXiv:0901.3186, for the weighted form and its splitting.
- V. Maz'ya, *Seventy five (thousand) unsolved problems in analysis and partial differential equations*, Integral Equations Operator Theory 90 (2018), Problem 42, for the question in all domains.
