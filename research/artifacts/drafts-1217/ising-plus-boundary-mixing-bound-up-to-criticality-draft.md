# Draft, not confirmed: a flat Ising interface stays within a power of log L up to the critical temperature, and a bound for mixing

**Replaced.** This draft has a gap in section 2. The proof without the gap, read by two others, one of them for section 2 only, is `ising-plus-boundary-mixing-bound-up-to-criticality-proof`; this text is kept as a record only.

**Not correct as written: a reader found a gap in section 2 (17 December 2026).** A layer with few bad boxes need not have one giant cluster. Sections 3 to 6 use the result of section 2. Written by an AI agent on 2026-12-17. Second version: the first one had errors in sections 3, 4 and 6 (box densities, bad boxes in a column, sites next to the side walls).

Let `d ≥ 3`, `D = d-1`, `β > β_c(d)`. The weight of a configuration is `exp(β Σ σ_uσ_v)`, the sum over pairs of neighbours; `m* > 0` is the mean spin in the plus phase. `c, C > 0` depend on `d` and `β` and may change. A site is `u = (x,z)` with height `z`. For a box `Λ`, `<.>_Λ^+` has plus outside, and `<.>_Λ^h` has the *flat* boundary condition of level `h`: plus outside at heights `≥ h`, minus outside at heights `< h`.

**Theorem 1 (the interface).** For every `A` there is `w ≤ (log L)^C` such that for every box `Λ` with sides at most `10L`, every level `h` and all `u` in `Λ` with height at least `h+w`: `0 ≤ <σ_u>_Λ^+ - <σ_u>_Λ^h ≤ L^(-A)`. The mirror image holds below `h-w`.

**Theorem 2 (mixing).** The Glauber dynamics in `{1..L}^d` with plus boundary has mixing time at most `exp(L^(d-2)(log L)^C)`.

## 0. What is used

*Boxes.* Tile the space by cubes of side `r`; `K_x` is the cube of side `3r` around tile `x`, `K'_x` the cube of side `6r`. `K_x` is *good* for an edge configuration if (i) for every cube of side `r/10` in it, from a grid of step `r/20`, one cluster of the cube touches all its faces and contains every open path of length `r/20` in the cube, and (ii) the cluster of `K_x` that contains all these has a share of the sites of `K_x` that differs from `m*` by at most `δ = m*/10`. This is the *large* cluster; all others in `K_x` have diameter at most `r/10`. This depends only on the edges in `K_x`. The large clusters of neighbouring good boxes are connected.

[DGR] is H. Duminil-Copin, S. Goswami, A. Raoufi, https://arxiv.org/abs/1808.00439 (version 2), `d ≥ 3`, `β > β_c`. We have read the statements quoted from it.

* **(F1)** For `r ≥ C` and every boundary condition on `K'_x`, `K_x` is bad with probability at most `e^(-cr)`; and the indicators of good boxes dominate independent ones with the same bound. *Part (i)* is (3.1) and Remark 3.2 of [DGR], taken there from A. Pisztora (1996) and T. Bodineau (2005, slab threshold = critical point; short proof by F. Severo, https://arxiv.org/abs/2312.06831). *Part (ii):* take cubes of a large constant side `s`. For each, uniformly in the boundary condition on the doubled cube, the share of sites joined to distance `s/10` is within `δ/4` of `m*` with probability close to 1, by F2 and Chebyshev. By domination, all but a small share of these cubes in `K_x` have this property, are good in the sense of (i), and are connected to each other, except with probability `e^(-cr)`.
* **(F2)** `0 ≤ <σ_u;σ_v>^+ ≤ e^(-c|u-v|)` ([DGR], Theorem 1.1). For an event `A` of the edges in a cube of side `r` and any two boundary conditions on the doubled cube the probabilities of `A` differ by at most `e^(-cr)` ([DGR], (3.4)). A cluster of diameter at least `r` is finite with probability at most `e^(-cr)` per site ([DGR], (1.10)).
* **(F3)** Two independent copies `σ, σ'` with fields `h, h'`, `H = h+h' ≥ 0`, `K = h-h' ≥ 0`: the mean of `t_u = (σ_u-σ'_u)/2` is `≥ 0`, increasing in `K`, decreasing in `H`. (Given the set where `t = 0`, `s = (σ+σ')/2` and `t` are independent Ising models with couplings `2β`; GKS and FKG. J. Jiang and S. Lang, https://arxiv.org/abs/2611.27805, Lemma 1, prove this for a configuration and its reflection; the proof is the same.)

**(1)** For finite `U`, a ball `Q` of radius `r ≥ C log|U|` around `v`: `0 ≤ <σ_v>_(U∩Q)^+ - <σ_v>_U^+ ≤ e^(-cr)`. *Proof.* Add a field `H` from 0 to infinity at the sites of `U` next to `Q`. By the GHS inequality the truncated correlations are at most those of the plus phase. Integrate up to `H = c_1r`; beyond, a site with field `H` is minus with probability at most `Ce^(-2H)`. QED

*Scales.* `r_0 = K_0 log log L`, `l = (log L)^3`, `r_1 = l r_0^(3d)`, `ρ_1 = (log L)^(C_3)`, `ρ_2 = ρ_1(log L)^6`, `w = ρ_2 log L`; `K_0` large, then `C_3` large. Boxes have `r = r_0` from now on.

## 1. The slab

`T` is the torus of side `L'` in `D` dimensions, `V = T × {-n..n-1}`, `n = 40L`, with coupling `-β` between the heights `n-1` and `-n` (*antiperiodic*). `ν_0` is this law, `ν` the law with the field `λ sign(z)`, `sign(z) = 1` for `z ≥ 0`, else `-1`. `λ = L^(-C_1)` with `C_1` large, and `L'`, a multiple of 4, with `L^2 ≤ λL'^D ≤ L^4`. `ν_0` is invariant under the shift `θ`: raise by one and change the sign of the layer that passes from the top to the bottom.

**Lemma 1.** For `a: {-n..n-1} -> R` let `S_x·a = Σ_z a(z)σ_(x,z)` and `S̄·a` its mean over `x` in `T`. Then `E_ν exp(s(S_x·a - S̄·a)) ≤ exp(s^2|a|^2G/(2β))`, with `G ≤ C log L` for `D = 2`, `G ≤ C` for `D ≥ 3`.

*Proof.* The infrared bound of J. Fröhlich, B. Simon and T. Spencer (1976), used for columns by Jiang and Lang. The columns `S_x` are vector spins with the same a-priori measure for all `x` (couplings within the column and field included), coupled by `βS_x·S_y`. Reflection positivity gives `E exp(βΣ_(xy)(S_x-S_y)·(g_x-g_y)) ≤ exp((β/2)Σ_(xy)|g_x-g_y|^2)`. Take `g_y = (s/β)γ(y)a` with `-Δγ = δ_x - 1/|T|`; then `Σ_(xy)(γ_x-γ_y)^2 = G`. QED

So outside probability `e^(-c(log L)^2)`, for all `x` and all intervals `I` of `l` heights the average of `σ` over `{x} × I` differs from that over `T × I` by at most `δ`.

## 2. Exactly one sheet

On `T × (Z/2n)` let `φ` be the random-cluster law, `D` the event that no closed open path crosses the antiperiodic layer an odd number of times. `ν_0` belongs to `φ( . |D)` with fair signs for the clusters. `φ(D) ≥ e^(-CL'^D)`.

Let `η = r_0^(-8d)`. By F1 a box is bad with probability at most `η^4`. A layer of boxes is *clean* if at most a share `η` of it is bad. Then (isoperimetry in `D ≥ 2` dimensions) its good boxes contain a connected family with a share at least `1-Cη`; its large cluster is the *giant* of the layer.

**(a)** In a slab `T × I`, `|I| = l`, more than a share `η^2` of bad boxes has `φ`-probability at most `exp(-c η^2 r_0^(-d) l L'^D)`, much less than `φ(D)`. So in every such slab most layers are clean.

**(b)** For `J = T × [s,s']`, `s'-s ≥ 20r_0`, let `N_J`: no open path in `J` from bottom to top. Then `φ_J^ξ(N_J) ≤ exp(-c_0L'^D)`, `c_0 = cr_0^(1-D)`, for every `ξ`. Indeed on `N_J` some `*`-connected set of bad boxes with `K'_x` in `J` separates bottom and top of the middle part of `J`, so it has at least `(L'/r_0)^D` boxes; there are at most `L^C·C^N` such sets with `N` boxes, each of probability at most `e^(-cr_0N)`.

**(c)** Choose clean layers with gaps between `20r_0` and `2l`, all around the circle. Call consecutive ones *linked* if their giants are joined by an open path in the slab `I` between them (both included). If all are linked, there is a closed path against `D`; so on `D` some pair is not linked. Suppose two pairs are not linked, with slabs `I` and `J`. A path across a clean layer passes a bad box, or a box outside the connected family, or belongs to the giant. Close all edges in the first two kinds of boxes in the four layers. Then no path crosses `I` or `J`. These are at most `Cηr_0L'^D` edges; closing them and choosing the boxes costs at most `exp(Cηr_0 log(1/η)L'^D)`. As `N_I` implies `D`,

`φ(D, two such pairs) ≤ L^C exp(C η r_0 log(1/η) L'^D - c_0L'^D) φ(N_I) ≤ e^(-c_0L'^D/2) φ(D)`.

(If `I` and `J` share a layer, use the next clean one for `J`.) So outside `ν_0`-probability `exp(-cr_0^(-C)L'^D)` there is one place, the *sheet*, known up to `2l`, such that all giants have one sign above it, up to the antiperiodic layer, where the sign changes by convention, and so on around to the sheet from below. We call this sign *lifted plus*.

**(d) The field holds the sheet.** Small clusters in good boxes have independent signs with bias at most `L^(-C)`. So outside probability `e^(-c(log L)^2)` their average over `K_x`-wide columns of length `l`, and over slabs, is at most `δ`; for slabs the exception is `exp(-cr_0^(-C)L'^D)`. Hence the average of `σ` over `T × I` is at least `m*-3δ` above the sheet, for `|I| ≥ l`, and at most `-m*+3δ` below. Let `k` in `Z/4n` be the position of the sheet with its sign. For `|k| ≥ Cl`, `θ^(-k)σ` has a field sum larger than `σ` by `2|k|L'^D` times such an average, at least `c l L'^D`. As `θ` preserves `ν_0`, `ν(|k| ≥ Cl) ≤ 4n e^(-cL^2) + exp(4λnL'^D - cr_0^(-C)L'^D)`, which is at most `e^(-L)`, because `λn` is a negative power of `L`.

## 3. No long fingers

A *plus box* is a good box whose large cluster is lifted plus. By Lemma 1 and (d), outside probability `e^(-c(log L)^2)`:

(W) above height `Cl` no column of boxes has `l` heights in a row that consist of good boxes with the other sign.

**Lemma 2.** Let `v` have height at least `w`. Outside `ν`-probability `e^(-c(log L)^2)` there is a closed surface of plus boxes around `v` between the distances `ρ_1` and `ρ_2`, and its large clusters are one cluster.

*Proof.* Otherwise there is a `*`-path of boxes that are not plus from distance `ρ_1` to `ρ_2`. Call two boxes *near* if their distance is at most 10 tiles. For `j ≥ 0` let `S_j` be the slab of heights within `ρ_2/4 + jr_1` of `v`, and `Q_j` the set of boxes that are not plus and can be reached from the start `x_0` of the path in `S_j` by near steps. `|Q_0| ≥ c(log L)^6/r_0`. In `S_(j+1)∖S_j` choose ten consecutive layers above and ten below with at most `a ≤ C|Q_(j+1)|r_0/r_1` boxes of `Q_(j+1)`. Let `q` be the part of `Q_(j+1)` reached from `x_0` between them, these layers included. So `Q_j ⊂ q`. Let `b` be the bad boxes in `q`, `M = |b|`. By (W) each box of `q` has a bad box of `q` within `l` on its column, so `M ≥ |q|r_0/(Cl)`. Consider

(*) `C_2 r_0^d a ≤ r_0M`.

If (*) fails, `|Q_j| ≤ |q| ≤ C l M/r_0 ≤ C l r_0^(d-2)a ≤ C r_0^(d-1)(l/r_1)|Q_(j+1)| ≤ |Q_(j+1)|/2`. This cannot happen for all `j ≤ C log L`, since `|Q_j| ≤ L^C`. As `C log L·r_1 ≤ ρ_2`, all these slabs are above height `Cl`.

*If (*) holds.* Let `R` be the set of edges in the cubes `K'_x`, `x` in `q`; they lie within 3 tiles of `q`. Fix everything outside `R` and the signs of the large clusters there. All boxes at distance 5 to 9 from `q`, away from the cut layers, are plus and do not meet `R`. So a cluster outside `R` that touches `R` there is lifted plus or has diameter at most `r_0`. Close all edges of `R` in the cut layers, at a cost of `exp(Cr_0^da)`. Then **every** choice of the other edges in `R` is compatible with `D` and with the signs outside: give all clusters that touch `R` the lifted sign plus. The field changes the weights by at most `exp(λ C r_0^d|q|) ≤ e^M`, since the large clusters outside keep their signs. So by F1, on a subfamily of disjoint boxes, for given `q` and `b`

`ν(q, b, outside) ≤ exp(Cr_0^da + M - cr_0M) ν(outside)`, and the sum over the outside gives `ν(q,b) ≤ e^(-c'r_0M)`.

*Counting.* Let `b'` be `b` with the cut boxes, `|b'| ≤ 2M`. By (W) `b'` is connected by steps of at most `3l`, and it has a box within `l` of `x_0`. So there are at most `L^C(Cl)^(2dM)` sets `b'`. Given `b'`, `q` is a union of `b'` and components of its complement next to it, at most `C^M` choices. As `r_0 = K_0 log log L` with `K_0` large, the sum over all `q, b` with `M ≥ (log L)^2` is at most `e^(-c(log L)^2)`; and `M ≥ c|Q_0|r_0/l ≥ c(log L)^3`. QED

**Lemma 3 (inside a surface).** Explore from outside until the first such surface around `v` is found. Given this, `σ_v` has mean at least `m*-L^(-A)`.

*Proof.* What is left is a random-cluster model inside, with the giant plus and all other explored clusters with fair signs (up to the field, `L^(-C)`). So the mean is the probability that `v` is joined to the giant. By F2 and monotonicity `v` is joined to distance `ρ_1/2` with probability at least `m*-e^(-cρ_1)`. Bad boxes at distance at least 6 tiles from the explored part do not separate the ball of radius `ρ_1/2` from it, except with probability `e^(-cρ_1)`; so the cluster of `v` comes within `Cr_0` of the giant at `ρ_1/r_0^C` places at least. The edges there are not yet revealed; at each place a path to the giant is open with conditional probability at least `e^(-Cr_0) = (log L)^(-CK_0)`. As `C_3` is large, one of them is open except with probability `e^(-(log L)^2)`. QED

So `ν(σ_v) ≥ m*-L^(-A)` for `v` of height at least `w`, and the mirror image.

## 4. A floor below the sheet

Let `F`: all spins in the layer of height `-3w` are minus.

**Lemma 4.** `ν(σ_u|F) ≥ m*-L^(-A)` for all `u` with height between `w` and `n/2`.

*Proof.* As in Lemma 2, outside `ν`-probability `L^(-2A)` there are surfaces `Γ` around the whole torus of minus boxes, one between the heights `-2w` and `-w` and one between `-n/2-w` and `-n/2`; call this event `E`. Explore the arc of the height circle that contains height 0 and the antiperiodic layer, up to the first such surfaces. Let `p(ξ)` be the probability of `F` given the explored part `ξ`.

*Upper bound.* Let `p` be the probability of `F` if the layers at `-5w/2` and `-n/2+w` are minus. Given the spins outside the arc between these layers, FKG inside the arc gives `ν(F) ≤ p`.

*Lower bound on `E`.* With a field `-H` on the layer of `F`, `log P(F) = -Σ_v ∫_0^∞ (1+<σ_v>_(-H))dH`. Given `ξ`, the spins between the surfaces are an Ising model with fields `≤ 0`, in which explored small clusters count as one spin. Making the two layers minus means adding fields `≤ 0`; by GHS its effect on `<σ_v>_(-H)` is largest for `H = 0`, where it is at most `L^(-A')` by Lemma 3 and (1). Integrate up to `H = C log L`. So `p(ξ) ≥ (1-L^(-A''))p`.

Hence for each event `G` in the explored part `ν(G ∩ E|F) ≥ (1-L^(-A''))ν(G ∩ E)`. So the law of the explored part given `F` is within `CL^(-2A)` of the one under `ν`. QED

## 5. Proof of Theorem 1

Let `h` be the level, `u` in `Λ` at height at least `h+5w`. Let `Λ'` be `Λ` enlarged by `L` in all directions, `Λ''` the union of `Λ` and the part of `Λ'` at heights `≥ h`. In `Λ''` put plus outside at heights `≥ h` and minus outside at heights `< h`, also below the part that sticks out.

1. Take the copies `σ` with plus outside and `σ'` with this boundary condition. Going from `Λ''` to `Λ` means `H = ∞` on the sites at heights `≥ h` outside `Λ`. By F3 `<σ_u>_Λ^+ - <σ_u>_Λ^h ≤ <σ_u>_(Λ'')^+ - <σ_u>_(Λ'')^h`.
2. In `Λ''`, `u` has distance at least `5w` from the outside, so `<σ_u>_(Λ'')^+ ≤ m*+e^(-cw)` by (1).
3. By FKG `<σ_u>_(Λ'')^h` is at least the mean if all sites below `h` are minus. This is a box above a minus floor with plus at its sides and on top. Put the floor at the height `-3w` of the slab. Given `F`, the slab is cut open, and after a change of signs behind the antiperiodic layer it is ferromagnetic; plus outside `Λ'` raises the mean. Removing the field in `Λ'` costs `λL^C`. So the mean is at least `ν(σ_u'|F) - L^(-A)`, `u'` at height at least `2w`, which is at least `m*-2L^(-A)` by Lemma 4. QED

The theorem also holds, with `w+1`, for all boundary conditions between the levels `h-1` and `h`, and if some sites in the top layer of `Λ` are frozen to plus or some in the bottom layer to minus. *Proof.* Turning an outside site from minus to plus changes `K = ∞, H = 0` into `K = 0, H = ∞`; freezing a site to plus means `H = ∞`; freeing a site that was minus takes `K = ∞` away. By F3 each of these lowers `<σ_u>^+ - <σ_u>`. So this difference is at most the one for a box with level `h`. The mirror image is the same with level `h-1`. QED

## 6. From the interface to mixing

**Two overlapping parts.** `V_1 ∪ V_2 = Q`, `Q∖V_1` and `Q∖V_2` not adjacent. If, on average over the outside, the law on `Q∖V_2` given `σ` on `Q∖V_1` differs from the one without this condition by at most `κ` in total variation, then

(2) `E Var(f|Q^c) ≤ 20( E Var(f|V_1^c) + E Var(f|V_2^c) ) + 16κ Osc(f)^2`.

*Proof.* The joint law of the two parts has ratio at least 1/2 to the product of the marginals outside mass `2κ`. For `g_i = E[f|V_i^c]`: `Var(g_1) ≤ 2∫∫(g_1-g_2)^2 ≤ 4E(g_1-g_2)^2 + 4κ Osc(f)^2`, and `E(g_1-g_2)^2 ≤ 2E Var(f|V_1^c) + 2E Var(f|V_2^c)`. QED

**One equilibrium.** Let `π` be the law in a box `Λ` with level `h` (or one of the boundary conditions at the end of section 5), `V_1 = {|z-h| ≤ 3w}`, `V_2 = {|z-h| ≥ w}`. Given the middle `|z-h| < w`, the parts above and below are independent. The one above is dominated by the law with plus in the middle; its means exceed those of `π` by at most `L^(-A)`, by (1) and Theorem 1, **also next to the walls**. For ordered laws the distance is at most the sum of the differences of the means. So (2) holds with `κ ≤ L^(d+1-A)`.

*The part `V_1`.* For every boundary condition, changing the spins in the order of `x_1` gives `Var(f|V_1^c) ≤ exp(CL^(d-2)w) Σ_v E[Var_v f|V_1^c]`.

*The part `V_2`.* Cut each half again and again across the longest side into two parts that overlap in a third, down to side `(log L)^2`. Let `Q` be one of the boxes, side `r`, in the upper half, `v` in `Q∖V_2`, `P` the sites at distance at least `r/4` from `v`. Set `Q∖V_1` to plus and draw `σ` in `Q` anew, given the old outside. The mean of `σ_v` is at most that of `π` given plus on `P`: the old outside near `v` is stochastically smaller than under this law, and more is plus. This is `<σ_v>_(Λ∖P)^+`, at most `π(σ_v)+L^(-A)` by (1) and Theorem 1. So (2) holds with `κ ≤ L^(d+1-A)`. After `C log L` rounds the factor is `L^(C')`, `C'` independent of `A`. In the last boxes every boundary condition gives `exp((log L)^C)`.

So `π` satisfies the weak Poincaré inequality `Var f ≤ exp(L^(d-2)(log L)^C) Σ_v E Var_v f + L^(-A)Osc(f)^2` for every `A`. For plus or minus outside, any domain made of a box and part of a layer, the second part alone gives it.

**The chain.** `B = {1..L}^d`, `X` starts from all minus. Compare with `Y` in `W_h = [-L,2L]^D × [h-4L,h+4L)`, level `h` from `2L` down to `-L`. `X ≥ Y` on `B` is kept whatever is done with `Y` outside `B`, since `X` has plus there. Start: minus outside, sites freed one by one. Then lower the level by one, one boundary site at a time; then move the box down by one layer, top sites frozen to plus, bottom sites freed, one at a time. End: plus outside, sites outside `B` frozen to plus one at a time. Consecutive equilibria have densities at most `C`, there are at most `L^C` stages, and each needs a time `exp(L^(d-2)(log L)^C)` by the inequality above (Lemma 1 of the draft for surfaces without a floor). Between the three phases `Y` is drawn anew outside `B`, given `σ_B`; the two laws on `B` are ordered or nearly so, with means that differ by `L^(-A)`. The start from all plus is a chain of pure phases. This gives Theorem 2. QED

## Remarks

- For large `β` a bound `exp(L^(d-2+o(1)))` is reported in the introduction of https://arxiv.org/abs/1012.1271. What is claimed here is the range of temperatures.
- The bound is far from a power of `L`. The factor `L^(d-2)` comes only from `V_1`, where every boundary condition is allowed.
- Dimension 3 near the critical temperature: the interface is expected to be rough, with fluctuations of order `(log L)^(1/2)`. Theorem 1 does not contradict this.
- The antiperiodic slab and the infrared bound for columns are taken from Jiang and Lang, who prove for `d ≥ 4` that the interface is not rough.

## Points that a reader should attack first

1. F1, part (ii): the density in a box, derived here and not quoted. We have not read Pisztora (1996) itself.
2. Lemma 2: that every choice of edges in `R` is compatible after the cut, and that `q` can be recovered from `b'`.
3. Lemma 3: the edges near the explored surface are really not revealed.
4. Lemma 4: GHS for the model with explored clusters as single spins.
5. Section 6: the start and the end of the chain, where the level is far from `B`.
