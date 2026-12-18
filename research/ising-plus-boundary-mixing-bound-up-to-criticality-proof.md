---
rg: 2
id: ising-plus-boundary-mixing-bound-up-to-criticality-proof
kind: route
title: "All columns of the interface look alike, by the infrared bound; so there is one sheet without long fingers, and one sweep over thin slabs forgets the start"
target: ising-plus-boundary-mixing-bound-up-to-criticality
requires: []
---

Let `d ≥ 3`, `D = d-1`, `β > β_c(d)`. The weight of a configuration is `exp(β Σ σ_uσ_v)`, the sum over pairs of neighbours; `m* > 0` is the mean spin in the plus phase. `c, C > 0` depend on `d`, on `β` and on the number `A` of Theorem 1, and may change. A site is `u = (x,z)` with height `z`. For a box `Λ`, `<.>_Λ^+` has plus outside, and `<.>_Λ^h` has the *flat* boundary condition of level `h`: plus outside at heights `≥ h`, minus outside at heights `< h`.

**Theorem 1 (the interface).** For every `A` there is `w ≤ (log L)^C` such that for every box `Λ` with sides at most `10L`, every level `h` and all `u` in `Λ` with height at least `h+w`: `0 ≤ <σ_u>_Λ^+ - <σ_u>_Λ^h ≤ L^(-A)`. The mirror image holds below `h-w`.

**Theorem 2 (mixing).** The Glauber dynamics in `{1..L}^d` with plus boundary has mixing time at most `exp(L^(d-2)(log L)^C)`.

## 0. What is used

*Boxes.* Tile the space by cubes of side `r`; `K_x` is the cube of side `3r` around tile `x`, `K'_x` the cube of side `6r`. `K_x` is *good* for an edge configuration if (i) for every cube of side `r/10` in it, from a grid of step `r/20`, one cluster of the cube touches all its faces and contains every open path of length `r/20` in the cube, and (ii) the cluster of `K_x` that contains all these has a share of the sites of `K_x` that differs from `m*` by at most `δ = m*/10`; the same for its share of the sites of the tile `x`. This is the *large* cluster; all others in `K_x` have diameter at most `r/10`. This depends only on the edges in `K_x`. The large clusters of neighbouring good boxes are connected.

[DGR] is H. Duminil-Copin, S. Goswami, A. Raoufi, https://arxiv.org/abs/1808.00439 (version 2), `d ≥ 3`, `β > β_c`. We have read the statements quoted from it.

* **(F1)** For `r ≥ C` and every boundary condition on `K'_x`, `K_x` is bad with probability at most `e^(-cr)`; and the indicators of good boxes dominate independent ones with the same bound. *Part (i)* is (3.1) and Remark 3.2 of [DGR], taken there from A. Pisztora (1996) and T. Bodineau (2005, slab threshold = critical point; short proof by F. Severo, https://arxiv.org/abs/2312.06831). *Part (ii):* take cubes of a large constant side `s`. For each, uniformly in the boundary condition on the doubled cube, the share of sites joined to distance `s/10` is within `δ/4` of `m*` with probability close to 1, by F2 and Chebyshev. By domination, all but a small share of these cubes in `K_x` have this property, are good in the sense of (i), and are connected to each other, except with probability `e^(-cr)`.
* **(F2)** `0 ≤ <σ_u;σ_v>^+ ≤ e^(-c|u-v|)` ([DGR], Theorem 1.1). For an event `A` of the edges in a cube of side `r` and any two boundary conditions on the doubled cube the probabilities of `A` differ by at most `e^(-cr)` ([DGR], (3.4)). A cluster of diameter at least `r` is finite with probability at most `e^(-cr)` per site ([DGR], (1.10)).
* **(F3)** Two independent copies `σ, σ'` with fields `h, h'`, `H = h+h' ≥ 0`, `K = h-h' ≥ 0`: the mean of `t_u = (σ_u-σ'_u)/2` is `≥ 0`, increasing in `K`, decreasing in `H`. (Given the set where `t = 0`, `s = (σ+σ')/2` and `t` are independent Ising models with couplings `2β`; GKS and FKG. J. Jiang and S. Lang, https://arxiv.org/abs/2611.27805, Lemma 1, prove this for a configuration and its reflection; the proof is the same.)

**(1)** For finite `U`, a ball `Q` of radius `r ≥ C log|U|` around `v`: `0 ≤ <σ_v>_(U∩Q)^+ - <σ_v>_U^+ ≤ e^(-cr)`. *Proof.* Add a field `H` from 0 to infinity at the sites of `U` next to `Q`. By the GHS inequality the truncated correlations are at most those of the plus phase. Integrate up to `H = c_1r`; beyond, a site with field `H` is minus with probability at most `Ce^(-2H)`. QED

*Scales.* `r_0 = K_0 log log L`, `η = r_0^(-8d)`, `l = (log L)^4`, `l_1 = C r_0^D l`, `r_1 = l r_0^(3d)`, `ρ_1 = (log L)^(C_3)`, `ρ_2 = ρ_1(log L)^6`, `w = ρ_2 log L`; `K_0` large, then `C_3` large. Boxes have `r = r_0` from now on. Lengths are rounded so that they fit together.

## 1. The slab

`T` is the torus of side `L'` in `D` dimensions, `V = T × {-n..n-1}`, `n = 40L`, with coupling `-β` between the heights `n-1` and `-n` (*antiperiodic*). `ν_0` is this law, `ν` the law with the field `λ sign(z)`, `sign(z) = 1` for `z ≥ 0`, else `-1`. `λ = L^(-C_1)` with `C_1` large, and `L'`, a multiple of 4, with `L^2 ≤ λL'^D ≤ L^4`. `ν_0` is invariant under the shift `θ`: raise by one and change the sign of the layer that passes from the top to the bottom.

**Lemma 1.** For `a: {-n..n-1} -> R` let `S_x·a = Σ_z a(z)σ_(x,z)` and `S̄·a` its mean over `x` in `T`. Then `E_ν exp(s(S_x·a - S̄·a)) ≤ exp(s^2|a|^2G/(2β))`, with `G ≤ C log L` for `D = 2`, `G ≤ C` for `D ≥ 3`. The same for `ν_0`.

*Proof.* The infrared bound of J. Fröhlich, B. Simon and T. Spencer (1976), used for columns by Jiang and Lang. The columns `S_x` are vector spins with the same a-priori measure for all `x` (couplings within the column and field included), coupled by `βS_x·S_y`. Reflection positivity gives `E exp(βΣ_(xy)(S_x-S_y)·(g_x-g_y)) ≤ exp((β/2)Σ_(xy)|g_x-g_y|^2)`. Take `g_y = (s/β)γ(y)a` with `-Δγ = δ_x - 1/|T|`; then `Σ_(xy)(γ_x-γ_y)^2 = G`. QED

**Signs along an arc.** The heights form a circle `Z/2n`. Along an arc we use *lifted* spins: the sign changes by convention where the arc passes the antiperiodic layer. Lemma 1 holds for them too, since `a` is arbitrary. Let `𝓛` be the event that for all `x` and all arcs `I` of `l` heights the average of the lifted spins over `{x} × I` differs from their average `M_I` over `T × I` by at most `ηm*/4`. As `|a|^2 = 1/l`, `𝓛` fails with probability at most `L^C exp(-cη^2 l/log L) ≤ e^(-(log L)^2)`, under `ν` and under `ν_0`.

## 2. Exactly one sheet

On `T × (Z/2n)` let `φ` be the random-cluster law, `D` the event that no closed open path crosses the antiperiodic layer an odd number of times. `ν_0` belongs to `φ( . |D)` with fair signs for the clusters. `φ(D) ≥ e^(-CL'^D)`: close the edges between two layers. Let `N = L'/r_0`; so `T` carries `N^D` columns of boxes. `I` is always an arc of `l` heights that consists of `l/r_0` layers of boxes. A good box is *plus* or *minus* according to the lifted sign of its large cluster.

**(a) Typical facts.** Outside `ν_0`-probability `exp(-L'^D)`, for every `I`:

1. at most a share `η^2` of the boxes in `T × I` is bad;
2. the share of the sites joined to distance `r_0` is within `η^2` of `m*` in `T × I`, and also in all but a share `η` of the columns of boxes in `I`;
3. the sum of the signs of the sites that are not joined to distance `r_0` has absolute value at most `η^2` times the number of sites, in `T × I`, and in all but a share `η` of the columns.

*Proof.* First for `φ` without the condition `D`, with fair signs for the clusters of diameter less than `2r_0`; these clusters do not go around the circle, so their signs are free also under `D`. By F1, F2 and domination we have deviations in a field of local variables with range `Cr_0`, and their probabilities are at most `exp(-l L'^D r_0^(-C))`. For the columns: a single one fails with probability at most `exp(-l r_0^(-C))`, given all that is further than `Cr_0`, and `ηN^D` of them must fail. As `l` is a power of `log L`, this is at most `exp(-L'^D)φ(D)`. Divide by `φ(D)`. QED

We call the columns without exception in 2 and 3 *typical*. A typical column in `I` that consists of plus boxes only has mean at least `m*-2η^2`: in a good box the sites joined to distance `r_0` are those of the large cluster. A column without a bad box consists of plus boxes only or of minus boxes only.

**(b) Crossed arcs.** Call `I` *crossed* if `|M_I| < m*(1-η)`. If `𝓛` and (a) hold and `I` is crossed, then **all but a share `2η` of the columns in `I` contain a bad box**: by `𝓛` each column has a mean of absolute value at most `m*(1-3η/4)`, which is less than `m*-2η^2`. Call this last property of the edges `𝓑_I`. By domination, for every configuration outside an arc that contains `K'_x` for all boxes of `I`,

`φ(𝓑_I) ≤ 2^(N^D)( (l/r_0)e^(-cr_0) )^((1-2η)N^D) ≤ e^(-c'r_0N^D)`,

since `log l = (4/K_0)r_0` and `K_0` is large. Fix a tiling `𝒯` of the circle by arcs `I`. For `m` crossed arcs of `𝒯` the bound is `(2n)^m e^(-c'r_0mN^D)`. As `L'^D = r_0^DN^D`, at most `Cr_0^(D-1)` arcs of `𝒯` are crossed, outside `φ`-probability `exp(-L'^D)φ(D)`.

**(c) Blocks.** Let `I` be not crossed and `M_I > 0`. By (a), `M_I` is at most `m*+3η^2` minus twice the share of the sites in the large clusters of minus boxes. Each minus box has at least a share `m*-δ` of such sites. So at most a share `Cη` of the boxes in `I` is not plus. Hence `I` contains a *plus block*: 20 consecutive layers, not among the three first or last ones of `I`, in each of which at most a share `C'η` of the boxes is not plus. The same for `M_I < 0` and minus. Choose one block in each arc of `𝒯` that is not crossed. By (b) the gaps between consecutive ones are at most `l_1/4`.

*Closing edges.* For at most four of these blocks close all edges in the `K_x` of their boxes that do not have the sign of the block. This changes `φ`-probabilities by at most a factor `exp(Cη r_0^d log(1/η)N^D)`, the choice of the boxes included; so by less than `e^(c'r_0N^D/4)`. Afterwards an open path that crosses seven layers of the block runs only through tiles of boxes with its sign, and it belongs there to their large clusters. **So it has the sign of the block.**

**(d) One change of the sign.** Go around the circle from block to block. The number of changes of the lifted sign is odd. Suppose that there are two, from `B_1` to `B_1'` and from `B_2` to `B_2'`. Let `I_1` be the arc from the middle of `B_1` to the middle of `B_1'`, `I_2` the same for the second pair; they are disjoint, also if `B_1' = B_2`. Take three layers away at each end; this gives `I_1°`, `I_2°`. After the closing no open path crosses `I_1°` or `I_2°`, since it would have both signs. Let `N_I` be the event that no open path in `T × I` crosses `I°`. It depends on the edges in `T × I`, and it implies that every column of boxes in `I°` contains a bad box. So, as in (b), `φ(N_(I_2)) ≤ e^(-c'r_0N^D)`, whatever is outside `I_2`. And `N_(I_1)` implies `D`, since a closed path against `D` would cross `I_1°`. So

`φ(D, two changes) ≤ e^(c'r_0N^D/4) φ(N_(I_1) ∩ N_(I_2)) ≤ e^(-c'r_0N^D/2) φ(D)`,

after a factor `(2n)^4` for the choice of the blocks.

**(e) No crossed arc elsewhere.** Let `B`, `B'` be two blocks of the same lifted sign along the arc `A` from the middle of `B` to the middle of `B'`, `|A| ≤ l_1`, and `I` a crossed arc in `A` that does not meet the arcs of `𝒯` which contain `B` and `B'`. Let `A^c` be the rest of the circle. Along `A^c`, `B` and `B'` have opposite lifted signs, since the sign changes once by convention on the full circle. So after the closing no open path crosses `(A^c)°`, and this implies `D`, **whatever the edges in `A` are**. By the distance of the blocks from the ends of their arcs the closing does not touch the boxes of `I`. So

`φ(D, 𝓑_I, B and B' like this) ≤ e^(c'r_0N^D/4) φ(N_(A^c) ∩ 𝓑_I) ≤ e^(-c'r_0N^D/2) φ(D)`.

**Result.** Let `𝓝` be the event that (a) and `𝓛` hold, that there is exactly one change of sign, at a place `k` known up to `l_1/2`, the *sheet*, and that **every arc `I` at distance at least `l_1` from `k` has `M_I ≥ m*(1-η)` above the sheet and `M_I ≤ -m*(1-η)` below it**, in lifted spins, with the sign chosen such that above the sheet it is plus. Then `ν_0(𝓛∖𝓝) ≤ exp(-cr_0^(1-D)L'^D)`. *Proof.* For the arcs of `𝒯` this follows from (b), (d), (e), and already at distance at least `3l_1/4` from `k`, since the gaps between consecutive blocks are at most `l_1/4`. Let `I` be another arc at distance at least `l_1`, for instance above the sheet, and `I_0`, `I_3` the nearest arcs of `𝒯` on both sides that do not meet it. These two, and the arcs of `𝒯` that cover `I`, have distance at least `l_1-2l ≥ 3l_1/4` from `k`. So they are not crossed and have plus blocks. If `I` is crossed, this is the case (e). If not, and if `M_I < 0`, all but a share `Cη` of its boxes would be minus; but `I` is covered by two arcs of `𝒯` in which at most a share `Cη` is not plus. QED

**(f) The field holds the sheet.** Let `k` in `Z/4n` be the position of the sheet with its sign, `k = 0` if plus is above height 0. On `𝓝`, for `|k| ≥ Cl_1`, the field sum `Σ sign(z)σ` is larger for `θ^(-k)σ` than for `σ`, by twice the sum of the lifted spins, with the sign that they have there, over the `|k|` heights between 0 and `k`. This is at least `c l_1L'^D`, since at most `2l_1` of these heights are near the sheet. As `θ` preserves `ν_0`, the part of `𝓝` with this `k` has `ν`-probability at most `exp(-2λc l_1L'^D) ≤ e^(-cL^2)`. Outside `𝓝`: `ν(𝓛^c) ≤ e^(-(log L)^2)` by Lemma 1 for `ν` itself, and `ν(𝓛∖𝓝) ≤ exp(4λnL'^D)ν_0(𝓛∖𝓝)`, which is at most `e^(-L)`, because `λn` is a negative power of `L`. So outside `ν`-probability `2e^(-(log L)^2)`, `𝓝` holds with `|k| ≤ Cl_1`.

## 3. No long fingers

Cutting off long fingers of the random-cluster interface where they are thin is the method of T. Bodineau and D. Ioffe (Ann. Henri Poincaré 5, 2004, section 4), who trace it to the minimal section method of O. Benois, T. Bodineau, P. Buttà and E. Presutti (Markov Process. Related Fields 3, 1997). What differs here is the input, (W), which comes from the infrared bound, and the scale, a power of `log L`.

A *plus box* is a good box whose large cluster is lifted plus. Outside `ν`-probability `e^(-c(log L)^2)`:

(W) above height `Cl_1` no column of boxes has `l` heights in a row that consist of good boxes with the other sign.

*Proof.* By (f) and `𝓛` the mean of each column over such heights is at least `m*(1-2η)`. For minus boxes it is at most `-m*+δ` plus the mean of the signs of the small clusters. These are independent, given the edges, with bias at most `L^(-C)`; so this mean is larger than `δ` for some column with probability at most `L^C exp(-l r_0^(-C))`. QED

**Lemma 2.** Let `v` have height at least `w`. Outside `ν`-probability `e^(-c(log L)^2)` there is a closed surface of plus boxes around `v` between the distances `ρ_1` and `ρ_2`, and its large clusters are one cluster.

*Proof.* Otherwise there is a `*`-path of boxes that are not plus from distance `ρ_1` to `ρ_2`. Call two boxes *near* if their distance is at most 10 tiles. For `j ≥ 0` let `S_j` be the slab of heights within `ρ_2/4 + jr_1` of `v`, and `Q_j` the set of boxes that are not plus and can be reached from the start `x_0` of the path in `S_j` by near steps. `|Q_0| ≥ cρ_2/r_0`. In `S_(j+1)∖S_j` choose ten consecutive layers above and ten below with at most `a ≤ C|Q_(j+1)|r_0/r_1` boxes of `Q_(j+1)`. Let `q` be the part of `Q_(j+1)` reached from `x_0` between them, these layers included. So `Q_j ⊂ q`. Let `b` be the bad boxes in `q`, `M = |b|`. By (W) each box of `q` has a bad box of `q` within `l` on its column, so `M ≥ |q|r_0/(Cl)`. Consider

(*) `C_2 r_0^d a ≤ r_0M`.

If (*) fails, `|Q_j| ≤ |q| ≤ C l M/r_0 ≤ C l r_0^(d-2)a ≤ C r_0^(d-1)(l/r_1)|Q_(j+1)| ≤ |Q_(j+1)|/2`. This cannot happen for all `j ≤ C log L`, since `|Q_j| ≤ L^C`. As `C log L·r_1 ≤ ρ_2`, all these slabs are above height `Cl_1`.

*If (*) holds.* Of each ten cut layers take the four in the middle. The edges of the cubes `K'_x`, `x` in `q`, in these eight layers belong to at most `a` boxes `x`, since such a box lies in the ten layers. Close them, at a cost of `exp(Cr_0^da)`. Let `R` be the set of the edges of the cubes `K'_x`, `x` in `q`, that lie between the closed layers. What lies beyond is not touched. Fix everything outside `R` and the signs of the large clusters there. A box within 3 tiles of `q` that is not in `q` is plus. So a cluster outside `R` that touches `R` is lifted plus or has diameter at most `r_0`. Then **every** choice of the edges in `R` is compatible with `D` and with the signs outside: give all clusters that touch `R` the lifted sign plus. The field changes the weights by at most `exp(λ C r_0^d|q|) ≤ e^M`, since the large clusters outside keep their signs. So by F1, on a subfamily of disjoint boxes, for given `q` and `b`

`ν(q, b, outside) ≤ exp(Cr_0^da + M - cr_0M) ν(outside)`, and the sum over the outside gives `ν(q,b) ≤ e^(-c'r_0M)`.

*Counting.* Let `b'` be `b` with the cut boxes, `|b'| ≤ 2M`. By (W) `b'` is connected by steps of at most `3l`, and it has a box within `l` of `x_0`. So there are at most `L^C(Cl)^(2dM)` sets `b'`. Given `b'`, `q` is a union of `b'` and components of its complement next to it, at most `C^M` choices. As `r_0 = K_0 log log L` with `K_0` large, the sum over all `q, b` with `M ≥ (log L)^2` is at most `e^(-c(log L)^2)`; and `M ≥ c|Q_0|r_0/l ≥ cρ_2/l ≥ (log L)^2`. QED

**Lemma 3 (inside a surface).** Explore from outside until the first such surface around `v` is found. Given this, `σ_v` has mean at least `m*-L^(-A)`; without the field `λ` inside, at least `m*-e^(-c(log L)^2)`.

*Proof.* What is left is a random-cluster model inside, with the cluster of the surface plus and all other explored clusters with fair signs (up to the field, `L^(-C)`). So the mean is the probability that `v` is joined to the surface. By F2 and monotonicity `v` is joined to distance `ρ_1/2` with probability at least `m*-e^(-cρ_1)`. Bad boxes at distance at least 6 tiles from the explored part do not separate the ball of radius `ρ_1/2` from it, except with probability `e^(-cρ_1)`; so the cluster of `v` comes within `Cr_0` of the cluster of the surface at `ρ_1/r_0^C` places at least. The edges there are not yet revealed; at each place a path to it is open with conditional probability at least `e^(-Cr_0) = (log L)^(-CK_0)`. As `C_3` is large, one of them is open except with probability `e^(-(log L)^2)`. QED

So `ν(σ_v) ≥ m*-L^(-A)` for `v` of height at least `w`, and the mirror image.

## 4. A floor below the sheet

Let `F`: all spins in the layer of height `-3w` are minus.

**Lemma 4.** `ν(σ_u|F) ≥ m*-L^(-A)` for all `u` with height between `w` and `n/2`.

*Proof.* As in Lemma 2, outside `ν`-probability `L^(-2A)` there are surfaces `Γ` around the whole torus of minus boxes, one between the heights `-2w` and `-w` and one between `-n/2-w` and `-n/2`; call this event `E`. Explore the arc of the height circle that contains height 0 and the antiperiodic layer, up to the first such surfaces. Let `p(ξ)` be the probability of `F` given the explored part `ξ`.

*Upper bound.* Let `p` be the probability of `F` if the layers at `-5w/2` and `-n/2+w` are minus. Given the spins outside the arc between these layers, FKG inside the arc gives `ν(F) ≤ p`.

*Lower bound on `E`.* With a field `-H` on the layer of `F`, `log P(F) = -Σ_v ∫_0^∞ (1+<σ_v>_(-H))dH`. Given `ξ`, the spins between the surfaces are an Ising model with fields `≤ 0`, in which explored small clusters count as one spin. Making the two layers minus means adding fields `≤ 0`. By GHS its effect on `<σ_v>_(-H)` is largest if `H = 0` and also the field `-λ` is replaced by 0. There it is at most `e^(-c(log L)^2)`, by Lemma 3 without field and (1). Integrate up to `H = C log L`; beyond, the integrand is at most `Ce^(-2H)`. So `p(ξ) ≥ (1-L^(-A''))p`; here `A''` may be as large as we like, compared with the power of `L` in `L'^D`.

Hence for each event `G` in the explored part `ν(G ∩ E|F) ≥ (1-L^(-A''))ν(G ∩ E)`. So the law of the explored part given `F` is within `CL^(-2A)` of the one under `ν`. QED

## 5. Proof of Theorem 1

Let `h` be the level, `u` in `Λ` at height at least `h+5w`. Let `Λ'` be `Λ` enlarged by `L` in all directions, `Λ''` the union of `Λ` and the part of `Λ'` at heights `≥ h`. In `Λ''` put plus outside at heights `≥ h` and minus outside at heights `< h`, also below the part that sticks out.

1. Take the copies `σ` with plus outside and `σ'` with this boundary condition. Going from `Λ''` to `Λ` means `H = ∞` on the sites at heights `≥ h` outside `Λ`. By F3 `<σ_u>_Λ^+ - <σ_u>_Λ^h ≤ <σ_u>_(Λ'')^+ - <σ_u>_(Λ'')^h`.
2. In `Λ''`, `u` has distance at least `5w` from the outside, so `<σ_u>_(Λ'')^+ ≤ m*+e^(-cw)` by (1).
3. By FKG `<σ_u>_(Λ'')^h` is at least the mean if all sites below `h` are minus. This is a box above a minus floor with plus at its sides and on top. Put the floor at the height `-3w` of the slab. Given `F`, the slab is cut open, and after a change of signs behind the antiperiodic layer it is ferromagnetic; plus outside `Λ'` raises the mean. Removing the field in `Λ'` costs `λL^C`. So the mean is at least `ν(σ_u'|F) - L^(-A)`, `u'` at height at least `2w`, which is at least `m*-2L^(-A)` by Lemma 4.

This is Theorem 1 with `5w` in the place of `w`. **From here on `w` is the `w` of Theorem 1.** QED

## 6. From the interface to mixing

This is the argument of N. Sugimine (J. Math. Kyoto Univ. 42, 2002, section 2), along the lines of F. Martinelli (1994), a block dynamics on slabs. Sugimine has the input, that a flat interface is not felt far from its level, at low temperature; here it is Theorem 1. The rest does not depend on the temperature. (In this section `n` is the number of slabs and `η` a configuration.)

Let `B = {1..L}^d` and `μ = <.>_B^+`. Take Theorem 1 with `A = d+2`, and `w ≥ log L`. For `1 ≤ i ≤ n = ⌈L/w⌉-1` let `Q_i` be the slab of the sites of `B` with heights in `((i-1)w,(i+1)w]`; `Q_n` ends at height `L`. *To redraw* `Q_i` means to draw the spins in it anew from their law under `μ` given all others. A *sweep* redraws `Q_1, Q_2, ..., Q_n` in this order.

**Lemma 5.** For every start `η` the law after one sweep has distance at most `nL^(-2) ≤ L^(-1)` from `μ` in total variation.

*Proof.* We show by induction: after step `i` the law of the spins at heights `≤ iw` has distance at most `iL^(-2)` from that under `μ`, and for `i = n` this holds for all spins. Suppose it holds for `i-1`. (For `i = 1` there is nothing below.) Before step `i` the spins at heights above `iw` are still those of `η`. At the cost of `(i-1)L^(-2)` we may assume that the spins at heights `≤ (i-1)w` have exactly their law under `μ`.

If `i = n`, redrawing `Q_n` gives exactly `μ`. Let `i < n`, let `B_i` be the box of the sites of `B` with heights `≤ (i+1)w`, and `κ` the law in `B_i` after the step: below `Q_i` it is that of `μ`, and in `Q_i` it is the law given these spins, `η` above and plus at the sides. Let `μ_i^+` and `μ_i^-` be the equilibria in `B_i` with plus outside at the sides and below, and with plus or minus above. By FKG `μ_i^- ≤ μ ≤ μ_i^+` in `B_i`. So the three laws are ordered in the same way below `Q_i`; and the law in `Q_i` is increasing in the spins below and above it. Hence also `μ_i^- ≤ κ ≤ μ_i^+`.

By Theorem 1, turned upside down, for the box `B_i` with the level at its top face, the means of a spin at height `≤ iw` under `μ_i^+` and `μ_i^-` differ by at most `L^(-d-2)`. In a monotone coupling two ordered laws differ at a site with probability half the difference of the means. So `κ` and `μ`, restricted to the heights `≤ iw`, both have distance at most `L^(-2)/2` from `μ_i^+`, and at most `L^(-2)` from each other. QED

**The block dynamics.** Redraw each `Q_i` at rate 1. With probability `e^(-n)/n!` the redrawings in a unit of time are exactly one sweep. So for any two starts the laws after a unit of time have distance at most `1 - e^(-n)/(2n!)`, and the spectral gap of this dynamics is at least `e^(-n)/(2n!) ≥ e^(-3L)`, since `n log n ≤ L`. That is,

(2) `Var_μ(f) ≤ e^(3L) Σ_i E_μ Var(f|Q_i^c)`.

**One slab.** For every boundary condition of `Q_i`

(3) `Var(f|Q_i^c) ≤ exp(CL^(d-2)w) Σ_(v in Q_i) E[Var_v f|Q_i^c]`.

*Proof.* Go from `σ` to `σ'` by changing the spins one by one in the order of `x_1`, and for equal `x_1` in lexicographic order. On the way the configuration is `σ'` on one part of `Q_i` and `σ` on the other, and at most `CL^(d-2)w` pairs of neighbours join the two parts. Let `ζ` be the present configuration and `ζ'` the one with the roles of `σ` and `σ'` exchanged. Then the product of the weights of `ζ` and `ζ'` is at least `exp(-CL^(d-2)w)` times the product of the weights of `σ` and `σ'`, and `ζ`, `ζ'` and the place on the way determine `σ` and `σ'`. The Cauchy-Schwarz inequality over the at most `L^d` changes gives (3). QED

*Proof of Theorem 2.* Each site lies in at most two slabs, and `L ≤ L^(d-2)w`. So by (2) and (3) the spectral gap of the Glauber dynamics in `B` is at least `exp(-CL^(d-2)w)`. The mixing time is at most `CL^d` times its inverse, since each configuration has a probability of at least `e^(-CL^d)`. As `w ≤ (log L)^C`, Theorem 2 follows. QED

## Remarks

- For large `β` a bound of the form of Theorem 2 is due to N. Sugimine (2002, Theorem 1.1): the spectral gap on the cube of side `2L` is at least `B exp(-βC L^(d-2)(log L)^2)`. What is added here is the range of temperatures.
- The bound is far from a power of `L`. The main factor comes from (3), where every boundary condition is allowed. The sweep in (2) costs less, at most `exp(C(L/w) log L)`, but this is not a power of `L` either.
- Dimension 3 near the critical temperature: the interface is expected to be rough, with fluctuations of order `(log L)^(1/2)`. Theorem 1 does not contradict this. It is about flat boundary conditions and about mean spins; it says nothing about tilted ones or about the size of the fluctuations.
- The antiperiodic slab and the infrared bound for columns are taken from Jiang and Lang, who prove for `d ≥ 4` that the interface is not rough. Making the box periodic only to the sides and using reflection positivity column by column is older: S. Shlosman and Y. Vignaud (2007, https://arxiv.org/abs/math-ph/0610060), with chessboard estimates.

**What we checked.** Written by an AI agent on 2026-12-17. A second AI agent read an earlier version line by line. It found a gap in section 2, where the proof that there is only one sheet used a giant cluster in each layer, and five smaller mistakes. It proposed the way around the gap that is used here, and after a second reading found this version correct. A third AI agent, who had worked on neither version, read section 2 independently, before seeing the other reports, and found it correct; two small corrections of that reader have been made since. Section 6 is newer than these readings: it replaces a longer argument, which the second agent had found correct, by the one of Sugimine. It was written by the author; a fourth AI agent read it, given Theorem 1, and found it correct. No human expert has read the proof, and no step was checked by computer. (F1) and (F2) are taken from [DGR], where we read the statements; the theorems of A. Pisztora and T. Bodineau we know only as quoted there. The infrared bound is used as a known fact.
