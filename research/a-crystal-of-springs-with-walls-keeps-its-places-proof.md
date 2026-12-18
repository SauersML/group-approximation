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

## 4. Walls

By the equality, the measure with walls is `μ` under the condition `G` that all cells are in `W`. `G` is rare on a large torus, but it costs very little per site, and an average over a block of fewer than `e^{cκw²}` sites can't notice so little.

Write `v(i) = y(i) - ai`, `D_b v` for its difference along the bond `b`, and `N = L³`. Let `μ_s` be `μ` under the condition that `|D_b v| ≤ s` for all bonds. This condition is convex and invariant under the shifts of the lattice. So `D_b v` has mean 0 under `μ_s` too, and Brascamp and Lieb, used for all measures with a linear term added, give for `μ` and all `μ_s`

    (1)   E exp( Σ λ_b·D_b v ) ≤ exp( C|λ|²/κ )   for all λ,        P(|D_b v| ≥ t) ≤ C e^{-cκt²}.

**Step 1: `μ(G) ≥ exp(-C N e^{-cκw²})`.** `G` contains the event that `|D_b v| ≤ w/2` for all `b`: since `|a-1| ≤ w/2`, all edges are then within `w` of 1, the diagonals are near `√2`, and no cell is turned inside out. Lower the bound `s` from infinity to `w/2`. It is enough that for `s ≥ w/2` and small `ε`

    (2)   μ_s( |D_b v| > s-ε ) ≤ (Cε/s) e^{-cκs²}:

then the event has at least the probability `exp(-C N ∫ e^{-cκs²} ds/s)`, with the integral from `w/2` to infinity.

*Proof of (2).* The density `p` of `x = D_b v` under `μ_s` is log-concave on the ball `|x| ≤ s`. Let `z` be its maximum. At least half of the mass lies in `|x| ≤ r`, `r = Cκ^{-1/2}`. If `|z| > s/8`, then `p((z+x)/2) ≥ p(x)` for these `x`, so at least 1/16 of the mass lies within `r/2` of `z/2`, hence in `|x| ≥ s/32`. For large `C_0` this contradicts (1). So `|z| ≤ s/8`. On every ray from `z` the density doesn't increase. So the last piece of the ray, of length at most `2ε`, has at most `Cε/s` times the mass of the piece of length `s/4` before it, and that one lies in `|x| ≥ s/4`. (The volume element changes by a bounded factor along these pieces.) Add up over the rays and use (1).

**Step 2: averages over blocks.** Let `S = Σ j_b D_b v` with `|j_b| ≤ CR^{-2}`, over the bonds in a ball of radius `CR`, `1 ≤ R ≤ CL`. Then

    E( |S|² | G ) ≤ (C/κ) ( 1/R + R² e^{-cκw²} ).

*Proof.* Take `M ≥ cN/R³` shifted copies `S_x` that have no bond in common. By (1), `E exp(Σ λ_x·S_x) ≤ exp(C|λ|²/(κR))` for vectors `λ_x`. Average over Gaussian `λ_x` of variance `cκR`: this gives `E exp(cκR Σ|S_x|²) ≤ e^{2M}`. Under the condition `G` it is at most `e^{2M}/μ(G)`. By Jensen's inequality and step 1, `cκR Σ E(|S_x|² | G) ≤ 2M + C N e^{-cκw²}`. All terms of the sum are equal, and `N/M ≤ CR³`.

**Step 3: two sites.** Let `A_k(i)` be the mean of `v` over the sites within `2^k` of `i`, and `2^K` the largest power of 2 up to `|i-j|`. Then `v(i) - v(j)` is the sum of `v(i) - A_0(i)`, of all `A_k(i) - A_{k+1}(i)` with `k < K`, of `A_K(i) - A_K(j)`, and of the same terms for `j` with the other sign. Each is an `S` as in step 2 with `R = 2^k`: compare the two means pair by pair along paths; of about `2^{6k}` pairs at most `C2^{4k}` use a given bond. So the root of the mean square of `v(i) - v(j)` is at most

    Cκ^{-1/2} Σ_{k≤K} ( 2^{-k/2} + 2^k e^{-cκw²/2} ) ≤ Cκ^{-1/2} ( 1 + |i-j| e^{-cκw²/2} ).

This is part 3. ∎

Two AI agents wrote this: one sections 1 to 3, the other section 4. Each part was read in an earlier version by a further AI agent, who found it correct. The author of sections 1 to 3 has checked section 4 in this form. No human expert has checked it.
