---
rg: 2
id: weighted-pin-test-fails-above-weight-two-proof
kind: route
title: "The square lattice with weight θ > 2 per loop has two phases; holes in it are switches that all know which phase it is"
target: weighted-pin-test-fails-above-weight-two
requires: []
---

**The proof in three lines.** The loops around the clusters of a planar random-cluster model with `q = θ²` have weight `θ` each, and for `q > 4` this model has two phases at its critical point. Cut some switches out of a large piece of it. Each hole acts as a switch, and all holes together have the law of independent coins that show 1 with chance `a < 1/2` in one phase and `1 − a > 1/2` in the other. Let two tracks read many different holes each, and let a track do well if it has seen more ones than zeros: in the rare phase both do well, in the other phase neither does.

**What is least sure.** Steps 2 and 3: that a hole acts as one switch, and which factors `θ` it carries. An outside reader (AI) has attacked exactly these, by hand and with a program of their own, and found them right. The quoted theorems were not checked, only their statements.

## Quoted

* **(F1)** For `q > 4` and `p_c = √q/(1+√q)` the free and the wired random-cluster measures `φ^0`, `φ^1` on `Z²` differ: Duminil-Copin, Gagnebin, Harel, Manolescu, Tassion, arXiv:1611.09877; short proof by Ray and Spinka, arXiv:1904.10557.
* **(F2)** For `p ∈ (0,1)`, `q ≥ 1` every weak limit of random-cluster measures on domains increasing to `Z²`, with any boundary conditions, is `λφ^0 + (1−λ)φ^1` with `λ ∈ [0,1]`: Glazman and Manolescu, arXiv:2106.02403, Corollary 1.8 with Theorem 1.6.
* **(F3)** Standard, see Section 2 of the same paper and Grimmett, *The Random-Cluster Model* (2006): `φ^0 ≤ φ^1` stochastically; both are invariant under the symmetries of `Z²` and tail trivial, hence mixing; finite energy; at `p_c` they are dual to each other; if they differ, clusters are finite under `φ^0` and dual clusters are finite under `φ^1`.

## Networks

A *crossing* has two in-ports and two out-ports. In state 0 it joins them straight, in state 1 swapped; the states are independent. Fixed wires join out-ports and sources to in-ports and sinks. This is a `Π` as in the claim: `V` = in-ports and `S`, `Π` = the wires after the swaps, and closed loops are the cycles that miss `S`.

*Loops around clusters.* Take a finite plane graph and put a crossing on each edge: open = swapped, with probability `u_e`. The strands run around the clusters, with the cluster on the left. There are `L = 2k + #open − #vertices` loops, `k` the number of clusters. So the weight `θ` for each loop gives the random-cluster model with `q = θ²` and `p_e/(1−p_e) = θ u_e/(1−u_e)`. For `u_e = 1/2` this is `p_c`.

## Step 1. Both phases, in any proportion

Add to the box of radius `ℓ` one vertex `g` outside, joined to every boundary vertex by an edge of parameter `λ`. Inside use `p_c`. Given the edges at `g`, the box has a boundary condition with at most one wired piece. For `λ = 0` it is free, for `λ → ∞` wired. By (F2) and compactness all these measures are, seen from the centre, uniformly close to the segment from `φ^0` to `φ^1` when `ℓ` is large, and so are their mixtures. The density of the central edge is continuous in `λ` and runs from near `φ^0(e)` to near `φ^1(e)`. These two numbers differ: with the stochastic order, equal densities would give `φ^0 = φ^1`. So for each `α ∈ (0,1)` one can choose `λ = λ_ℓ` such that the measures converge locally to `(1−α)φ^0 + αφ^1` as `ℓ → ∞`.

## Step 2. A hole acts as a switch

Fix `K`. Take out the crossings of `K` edges `e_1, …, e_K` near the centre, at mutual distance at least `R`. What remains is the *bulk*. One enters the bulk at hole `j` by the two ports where the crossing was left before, and comes out at the two ports where it was entered. Let `X_j = 1` if the ends of `e_j` are joined by open edges of the bulk, else 0. Let `U` be the event that some strand of the bulk runs from one hole to another.

*Off `U` the bulk acts at hole `j` as one crossing in state `X_j`.* Put `e_j` back, closed. If its ends lie in different clusters, two different loops pass `e_j`, one around each cluster. If they lie in the same cluster, one loop passes on both sides. So the two strands come back straight, or swapped.

*`U` is rare.* An infinite strand would have an infinite cluster on one side and an infinite dual cluster on the other. So under `φ^0` and `φ^1` all strands are finite almost surely, also given that `e_1, …, e_K` are closed. Hence the chance that a strand from a hole gets further than `R/2` tends to 0, first `ℓ → ∞`, then `R → ∞`.

*Joint law.* Let `f_i(x) = φ^i(e closed, X = x)` for one edge `e`. Then the chance that all `e_j` are closed and `X_j = x_j` for all `j` tends to `(1−α)∏f_0(x_j) + α∏f_1(x_j)`. For this replace `X_j` by the local event "joined within distance `s`"; the error is small uniformly in `R`, since strands are finite; use mixing for `R → ∞`, then let `s → ∞`.

## Step 3. What an outer network sees

Join the ports of the holes to an outer network that contains `S` and has no closed loop when every hole acts as a crossing. Let `L_0` be the number of loops of the bulk that pass no hole, and `L_c` the number of loops of the bulk when all `e_j` are put back closed.

* Off `U`: `L = L_0 = L_c − Σ_j (2 − X_j)`.
* On `U`: `L` and `L_c` both lie between `L_0` and `L_0 + 2K`, since any further loop uses one of the `2K` ports into the bulk.

So with respect to the random-cluster measure, restricted to "all `e_j` closed", the law `P_θ` has the density `θ^{ΣX_j}` off `U`, up to one constant, and a density between two constants that depend only on `θ` and `K` on `U`. As `U` is rare, the holes act in the limit as `K` crossings with the law

`(1−ε) · (independent coins with chance a of a 1) + ε · (independent coins with chance b of a 1)`,

independent of the crossings of the outer network. Here `a/(1−a) = θ f_0(1)/f_0(0)` and `b/(1−b) = θ f_1(1)/f_1(0)`, and `ε` runs through all of `(0,1)` as `α` does.

**`a = 1 − b < 1/2`.** Let `y_i = φ^i(X = 1)`. Given the bulk, `e` is open with chance `p_c = θ/(1+θ)` if `X = 1` and `p_c/(p_c + (1−p_c)θ²) = 1/(1+θ)` if `X = 0`. So `f_i(1)/f_i(0) = y_i/(θ(1−y_i))`, that is `a = y_0` and `b = y_1`. By duality `φ^0(e open) + φ^1(e open) = 1`, which gives `y_0 + y_1 = 1`; and `φ^0(e open) < φ^1(e open)` gives `y_0 < y_1`.

## Step 4. Two tracks that read many holes

Take two binary trees of depth `n`, `n` odd. Their `K = 2(2^n − 1)` nodes are the holes. The source `j ∈ T = {1,2}` enters tree `j` at the root. The two exits of a node, straight and swapped, lead to its two children, always into the first port; the second port of every node gets a source from `E`. There is no closed loop, and the track of `j` reads `n` different holes. A leaf is *good* if the way to it has more swaps than straight passages. Let `M` be the number of good leaves of a tree. Behind them put `M − 1` independent swaps that bring each good leaf to one special sink with chance `1/M`: swap leaf `i` with leaf `M` with chance `1/(i+1)`, for `i = 1, …, M−1`. The special sink of tree `j` is the point `j` of `T`; all other sinks are points of `E`.

Let `δ` be the chance of more ones than zeros among `n` coins with chance `a`. It tends to 0 as `n → ∞`, and it is also the chance of more zeros than ones for the coins with chance `b = 1 − a`. In the limit law of Step 3

`P_θ(σ(T) = T) ≥ ε(1 − 2δ)/M²` and `r ≤ (δ + ε)/M`.

With `ε = δ` the quotient `P_θ(σ(T) = T)/r²` is at least `(1 − 2δ)/(4δ)`. For given `C` choose `n` so large that this exceeds `C²`, then `ε = δ`, then `R`, then `ℓ` so large that the true values are as close to these as needed. ∎

## The same with the pins of `E` only

Pin tests are often written with the weight on all cycles that miss `E`, not `S = T ∪ E`. This changes the probability of `σ(T) = T` at most by the factor `θ^m`, here `θ²`. So this form fails too.
