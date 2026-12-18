---
rg: 2
id: a-radial-force-that-forces-the-fcc-crystal-proof
kind: route
title: "On the sphere of neighbours every cell has area at least pi/3, with equality only for the fcc star; at low temperature the number of missing neighbours is then small"
target: a-radial-force-that-forces-the-fcc-crystal
requires: []
---

**What the author is least sure of:** section 6, that the labels of a clean piece fit both perfect crystals up to `C_h δ`.

`C` and `c` are absolute constants. `α = arccos(1/3)`, about 70.5 degrees.

## 1. The star, for exact distances

**Lemma.** *Let `S` be a finite set of unit vectors in space such that `x·y = 1/2`, or `x·y = 0`, or `x·y ≤ -1/2` for all `x ≠ y` in `S`. Then `|S| ≤ 12`. If `|S| = 12`, then `S` is, up to an isometry, the set of the 12 shortest vectors of `Λ`.*

*Proof.* Call `x, y` in contact if `x·y = 1/2`, that is, at the angular distance 60 degrees. All other distances are at least 90 degrees.

*Contacts of one point.* Let `a`, `b` be contacts of `v`, and `θ` the angle at `v` between the arcs to `a` and `b`. Then `a·b = 1/4 + (3/4) cos θ`. The three cases `a·b = 1/2`, `= 0`, `≤ -1/2` give `θ = α`, `θ = π-α`, `θ = π`. So any two of the directions from `v` to its contacts make one of the angles `α, π-α, π`. Fix one direction, `0`. The others are among `±α, ±(π-α), π`. Two of these are allowed together only if their difference is again `α`, `π-α` or `π`; since `2α` and `π-2α` are not among these, this leaves subsets of `{α, π, π+α}` and of `{-α, π, π-α}`. So the directions always lie on **two lines through `v` that cross at the angle `α`**, and there are at most 4 contacts.

*The area of a cell.* Let `K(v)` be the set of all `x` on the sphere within 45 degrees of `v` that are at least as close to `v` as to every contact of `v`. Different cells have no interior points in common: for contacts by definition, and otherwise because the two caps of radius 45 degrees do not overlap. Let `v` have four contacts. Between two of them at the angle `α`, `K(v)` is the third part of the equilateral triangle with side 60 degrees, whose corners are at distance `arccos(√6/3) < 45` degrees from its centre. Between two contacts `a`, `b` at the angle `π-α` it is the fourth part of the square with corners `v, a, a+b-v, b`, whose centre is at distance exactly 45 degrees. The triangle has the angles `α` and the area `3α-π`, the square has the angles `π-α` and the area `2π-4α`. So

    |K(v)| = 2(3α-π)/3 + 2(2π-4α)/4 = π/3.

If `v` has fewer contacts, they are part of such a set of four directions, and `K(v)` is strictly larger: the points near the direction of a missing contact, at distances between 30 and 45 degrees, are not cut away by the other three.

*Counting.* The cells have disjoint interiors, so `|S| π/3 ≤ 4π`. If `|S| = 12`, each point has exactly four contacts.

*Equality.* Let `x, y` in `S` be in contact. The contact of `x` in the direction opposite to `y` is `x-y`, since `y + (x-y) = x = 2 cos 60° · x`. So

**(1)** `x, y ∈ S`, `x·y = 1/2`  ⟹  `x-y ∈ S`.

Take `v` and two contacts `a, b` of `v` with `a·b = 1/2`. By (1) the six vectors `±(v-a), ±(v-b), ±(a-b)` are in `S`. Since `(a-v)·a = 1/2`, (1) gives `-v`, and in the same way `-a` and `-b`. These are 12 different vectors, so they are all of `S`. Three vectors with inner products `1/2` generate the fcc lattice, and these are its 12 shortest vectors. ∎

## 2. The star, with errors

*Proof of (a) and (b).* Let `p` have the neighbours `q_1, ..., q_n`. Two of them have a distance at most `2+2δ`, and it is allowed. If there were allowed configurations with `n ≥ 13` for a sequence `δ → 0`, a limit of 13 of the vectors `q_i - p` would consist of 13 unit vectors with mutual distances in `{1, √2} ∪ [√3, 2]`, that is, with inner products `1/2`, `0` or `≤ -1/2`. The lemma excludes this. So `n ≤ 12` for `δ ≤ δ_0`. In the same way, for `n = 12` the star tends to that of `Λ` for `δ → 0`, up to isometries.

*The rate.* Let `R` be the set of the 12 shortest vectors, and write `q = p + g(x + u_x)` with a rotation `g` and small `u_x`, `x ∈ R`. (A rotation is enough, since `R = -R`.) The lengths of `x + u_x` are 1 up to `δ`; the distances of pairs with `x·y = 1/2` or `x·y = 0` are `1` or `√2` up to `δ`. It suffices that the linear part of these conditions is injective up to rotations. So let

    x·u_x = 0  for all x,        (x-y)·(u_x-u_y) = 0  if x·y is 1/2 or 0.

Together they say `x·u_y + y·u_x = 0` for these pairs. Take `v, a, b` as above. The linear map `A` with `Av = u_v`, `Aa = u_a`, `Ab = u_b` is then skew. Subtract this rotation, so `u_v = u_a = u_b = 0`. For `x = v-a` we have `x·v = 1/2`, `x·(-a) = 1/2`, `x·b = 0`. The pair with `v` gives `v·u_x = 0`, then `x·u_x = 0` gives `a·u_x = 0`, and the pair with `b` gives `b·u_x = 0`. So `u_x = 0`. The same argument works for the other differences, since each difference of two of `v, a, b` has the inner product `1/2` with the first, and 0 with the third; for `-x` use the second. For `-v` use the pairs with `a-v` and `b-v` and `v·u = 0`; so also for `-a`, `-b`. By the inverse function theorem `|u_x| ≤ Cδ` for a suitable `g`. ∎

The formula for `E` in (a) counts `-λ` for each pair of neighbours: `-(λ/2) Σ_p n_p`.

## 3. Ground states

*Proof of (c).* By (a) the energy per particle is at least `-6λ`, and equality means that `n_p = 12` for all `p` and that all neighbours have the distance exactly 1.

*Each star is exact.* The 12 unit vectors of a star are near `R` by (b). Pairs near `x·y = 1/2` are neighbours of each other, so their distance is exactly 1. The arcs of 60 degrees between them cut the sphere into 8 equilateral triangles and 6 quadrilaterals with four sides of 60 degrees. Let `2s`, `2t` be the diagonals of such a quadrilateral. Then `cos s cos t = 1/2`, and its area is `4A` with `tan(A/2) = tan(s/2) tan(t/2) =: μ`. With `P = tan²(s/2)`, `P' = tan²(t/2)` the condition reads `1 + PP' = 3(P+P')`, so `1 + μ² ≥ 6μ`, and near the square this means `μ ≤ 3-2√2`, with equality only for `s = t`, the square. The total area is `4π = 8(3α-π) + 6(2π-4α)`, so all six areas are as large as possible, and all six are squares. So all distances in the star used in section 2 are exact, and as the star is near `R`, it is an isometric copy of `R`.

*The stars fit together.* Let `p = 0` with the star `R`, and `q ∈ R`. The star `R_q` of `q` contains `-q`, and `q'-q` for each `q' ∈ R` with `q'·q = 1/2`. Choose two such `q'`, `q''` with `q'·q'' = 1/2`. The three vectors `-q, q'-q, q''-q` have the inner products `1/2`, and by (1) all of `R_q` is generated from them inside `Λ`. So `R_q = R`. Going on, the configuration contains `Λ`. No further particle fits, because every point has a distance at most `1/√2 < 1-δ` from `Λ`. ∎

*Pieces.* The same step with errors: if all particles within `m` steps of `p` have 12 neighbours, then these particles are `p + g(x + u_x)` with `x` in `Λ` within `m` steps of 0 and `|u_x| ≤ C_m δ`. Two neighbouring stars share six particles, `p`, `q` and four common neighbours, so their isometries differ by at most `Cδ`, after a change by a symmetry of `R`.

## 4. Positive temperature

*Proof of Theorem 2.* Consider the gas on the torus `ℝ³/LΛ` with `N_0 = L³` lattice places and volume `V = N_0/√2`, with the activity `z = e^{κ-6λ}`. Let `M = Σ_p (12-n_p)`. By (a) the weight of a configuration with `N` particles is at most `exp(κN - λM/2)`, relative to `dx/N!`.

*From below.* Let each lattice place have one particle within `δ/4`. This is allowed, `M = 0`, and the terms `w` give at most 6 per particle. So `Z ≥ exp(N_0(κ-a))` with `a ≤ C log(2/δ)`.

*The number of particles.* Let `n_p = 12`. In `Λ` the Voronoi cell is the rhombic dodecahedron of volume `1/√2`, bounded by the planes of the 12 neighbours. It lies in the ball of radius `1/√2`; the planes of the particles at distance `√2` only touch it, the others are farther away. So by (b) the cell of `p` has at least the volume `(1-Cδ)/√2`. At most `M` particles have fewer than 12 neighbours. Hence

    N ≤ N_0 (1+Cδ) + M.

*From above.* `Σ_N V^N/N! ≤ e^V ≤ e^{N_0}`. If `λ ≥ 2κ`, then

    P(M ≥ εN_0) ≤ exp( N_0 [ 1 + a + Cκδ - ε(λ/2-κ) ] ),
    P(N ≤ (1-ε)N_0) ≤ exp( N_0 [ 1 + a - εκ ] ).

Choose first `κ = (a+2)/ε`, then `λ = 2κ + 2(a+2+Cκδ)/ε`. Both probabilities are at most `e^{-N_0}`.

*Conclusion.* So up to an exponentially small probability at most `εN_0` particles have a missing neighbour. Such a particle lies within `m` steps of at most `13^m` others. For all the rest the configuration within `m` steps is a labelled piece of `Λ` with errors at most `C_m δ`. Given `m` and the wished accuracy, choose `δ` small, then `ε` smaller by the factor `2·13^m`, then `κ` and `λ`. The laws on the tori are invariant under translations. The potential has finite range and a hard core, and the places where it jumps have measure 0. So limits for `L → ∞` along subsequences are Gibbs states for `φ`, and the averages pass to the limit. ∎

## 5. Finite values

Replace the value `+∞` between `1+δ` and `√2-δ` and between `√2+δ` and `√3-δ` by `A`. Call a pair at such a distance bad, and a particle `p` bad if it belongs to a bad pair or if two of its neighbours form one. For a particle that is not bad, `n_p ≤ 12` as before. A bad particle has at most `C` neighbours, by the hard core, and each bad pair makes at most `C` particles bad. So

    E ≥ -6λN + (λ/2) Σ_(p not bad) (12-n_p) - Cλ·#(bad) + (A/C)·#(bad),

and for `A ≥ C'λ` each bad particle costs at least `λ/2`. So `E ≥ -6λN + λM'/2`, where `M'` is the sum of `12-n_p` over all `p` that are not bad, plus the number of bad particles. With `M'` in place of `M` the rest goes through; a particle that is not bad keeps its star and the volume of its cell, and `13^m` becomes `C^m`, since a bad particle can have more than 12 neighbours. Finally `φ` can be made continuous: let it rise to `A` where `δ/2 < |r-1| ≤ δ`, where `δ/2 < |r-√2| ≤ δ` and where `√3-δ ≤ r < √3-δ/2`. Larger values there only help in the bounds from above, and the bound for `Z` from below uses only distances with errors up to `δ/2`.

## 6. The price of a border

*Proof of Theorem 3.* `C`, `c` may now depend on `h`. Call a point `x` of the plane `z = 0` *clean* if all particles within the distance `m` of `x` have 12 neighbours; `m` is a large constant that depends only on `h`.

*The map of a clean point.* Let `x` be clean. By *Pieces* in section 3 the particles near `x` are a labelled piece of the fcc lattice up to errors `Cδ`, and there are no others. On the lower side the particles are exactly points of `Λ_-`, and these fix the labelled lattice up to `Cδ`. So each particle `q` near `x` gets a label `q^-` in `Λ_-`, with `|q^- - q| ≤ Cδ`, and with `q^- = q` on the lower side. In the same way it gets a label `q^+` in `Λ_+`, with `q^+ = q` on the upper side. Both labellings respect who is a neighbour of whom. So `q^+ = γ_x(q^-)` for an affine map `γ_x` that carries `Λ_-` onto `Λ_+`, and

**(2)** `|γ_x(y) - y| ≤ Cδ` for all `y` within the distance 1 of `x`.

The linear part `B_x` of `γ_x` is an isometry that carries the vectors of `Λ_-` to those of `Λ_+`, and `|B_x - 1| ≤ Cδ` by (2), used at more points. So it is a rotation, and it is the same for all clean `x`, since two of them differ by a symmetry of the lattice, and a symmetry close to 1 is 1. Call it `B`. If `x` and `x'` are clean and `|x-x'| ≤ 1`, then `γ_x = γ_{x'}`: both have the linear part `B`, so they differ by a vector of the lattice, and by (2) it is at most `Cδ` long, so it is 0.

*Different directions.* Let `θ > 0`. If there is a clean point at all, `B` is a rotation by an angle `θ' ≥ θ`. Choose a unit vector `e` in the plane that is orthogonal to its axis. Then `|(B-1)te| = 2t sin(θ'/2) ≥ ctθ`. Let the points `x, x+e, ..., x+te` all be clean. They have the same map `γ`, and by (2)

    ctθ ≤ |(B-1)te| = |(γ(x+te) - (x+te)) - (γ(x) - x)| ≤ 2Cδ.

So on every line in the direction `e`, among any `C(1+δ/θ)` consecutive points at distance 1 at least one is not clean. In the disk of radius `r` this gives at least `c min(1, θ/δ) r²` points at mutual distances at least 1 that are not clean. Near each of them there is a particle with a missing neighbour, and each particle is counted at most `C` times. If there is no clean point, the same follows at once.

*The same directions.* Let `θ = 0`. If `x` is clean, `B` is a symmetry of the directions close to 1, so `B = 1` and `γ_x` is a shift by at most `Cδ`. Then the shift from `Λ_-` to `Λ_+` is within `Cδ` of a vector of the lattice, against the assumption. So no point is clean. ∎

*Finite values.* With `A` in place of `+∞` as in section 5, *clean* means that all particles within `m` are not bad and have 12 neighbours. Theorem 3 then counts the particles that are bad or have a missing neighbour.
