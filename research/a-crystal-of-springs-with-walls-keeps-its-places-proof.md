---
rg: 2
id: a-crystal-of-springs-with-walls-keeps-its-places-proof
kind: route
title: "Add a constant pressure, take the supremum of the supporting paraboloids, and use the inequality of Brascamp and Lieb"
target: a-crystal-of-springs-with-walls-keeps-its-places
requires: []
---

`C, c > 0` are absolute; `w_1` is a small absolute number, and `w ≤ c w_1²`. `|·|` is the norm of a cell up to shifts, `X_0` the regular cell, `v_0` its volume. For the octahedron the signed volume is the sum over its eight flat faces. Every `X` in `W` is within `Cw` of a rotated cell `RX_0`.

## 1. Placements and cells

In a placement in the well all cells are in `W`. For two cells with a common face are not folded onto each other: then two particles would be at distance about `0.58`. So all cells have the same orientation, and it is the right one, since the signed volumes add up to the volume of the torus. Conversely, if all cells are in `W`, the placement is in the well: the map is a homeomorphism of the torus, nearly rigid near every site, so all other particles stay away.

Each bond lies in two tetrahedra and two octahedra. So the shares `1/4` add up to 1.

## 2. The lemma

This is the proof of Conti, Dolzmann, Kirchheim and Müller, Theorem 4.2, for tetrahedra and octahedra inside the well. It is written out because their cell is a cube, because their assumptions exclude plain springs (which have energy 0 for the mirror image of a cell too), and because the sizes are needed.

**For `X, Y` in `W`:  `h(Y) ≥ h(X) + h'(X)(Y-X) + c_2 κ w_1 |Y-X|²`.**

* *At a rotated cell the second derivative is at least `cκw_1`.* By invariance take `X_0`. Write a direction as `A = SX_0 + A'`, where `S` is its infinitesimal rotation. The springs give at least `cκ|A'|²`. For the volume, `vol(e^{tS}X_0)` is constant. So the second derivative in the direction `SX_0` is minus the first derivative in the direction `S²X_0`, that is `-v_0 tr(S²) = v_0|S|² > 0`. The mixed terms are at most `Cκw_1(|S||A'| + |A'|²)`, and a small `w_1` absorbs them. The third derivatives are at most `Cκ`. So the bound holds, with a smaller `c`, within distance `c'w_1` of every rotated cell.
* *`|Y-X| ≤ c''w_1`:* the segment from `X` to `Y` stays that near to a rotated cell. Integrate.
* *`|Y-X| ≥ c''w_1`:* first let `X = RX_0`, `Y = QX_0`. There the springs have no force, and

      h(Y) - h(X) - h'(X)(Y-X) = -κw_1v_0 tr(RᵀQ - 1) = (κw_1v_0/2)|Q-R|².

  In general `X` and `Y` are within `Cw` of such cells. This changes the terms by at most `Cκ(w² + w_1w + w|Y-X|)`, which is small against `κw_1|Y-X|²`, since `w ≤ cw_1²`.

For every cell `Z`, in the well or not, put

    Ψ(Z) = sup over X in W of [ h(X) + h'(X)(Z-X) + c_2κw_1|Z-X|² ].

`Ψ = h` on `W` by the inequality. `Ψ - c_2κw_1|Z|²` is a supremum of affine functions, so it is convex. `Ψ(RZ) = Ψ(Z)`, since `W` and `h` are invariant.

*The sum.* The signed volumes of all cells add up to the volume `V` of the torus, for every placement. So `Σ Ψ(y) = E(y) + κw_1V` for every placement in the well. The second derivative of `H = ΣΨ` is at least `cκw_1 Σ|D_b z|²`, summed over the bonds. (Where `Ψ` isn't smooth, this is meant for the difference of `H` and that quadratic form, which is convex.)

*Held particles.* If some particles are held and every cell with a free corner is complete, a free particle moves only inside the region that these cells fill. So their volume doesn't change, and the same equality holds for them.

## 3. The bounds

Let `μ` be the probability measure with density `e^{-H}` on all placements.

* *Mean.* `μ` is invariant under the shifts of the lattice. So the mean of `y(i+b) - y(i)` depends on `b` only, and along a closed line of the torus these add up to `aLb`. So `y(i) - y(j) - a(i-j)` has mean 0.
* *Size.* By Brascamp and Lieb each of its components has variance at most `C/(κw_1)` times `(f, G_L f)`, `f = 1_i - 1_j`, with `G_L` the inverse of the lattice Laplacian. In three dimensions this is bounded for all `L, i, j`. This is part 2 of the claim, as `w_1` is absolute. In the same way `D_b y` has Gaussian tails of variance `C/κ` around its mean `ab`.
* *Walls.* By the equality, the measure with walls is `μ` under the condition `G` that all cells are in `W`. If every edge and every diagonal changes by at most `w/4`, a cell is in `W`, since `|a-1| ≤ w/2`. So `1 - μ(G) ≤ CL³e^{-cκw²} ≤ 1/2` for `κ ≥ κ_0(w)` and `L ≤ exp(c'κw²)`, and the mean of the square under the condition is at most `1/μ(G) ≤ 2` times its mean under `μ`. This is part 3. ∎

One AI agent wrote this, and a second AI agent read an earlier version and found it correct. No human expert has checked it.
