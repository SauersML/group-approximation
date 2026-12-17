---
rg: 2
id: bounded-merger-rates-never-make-an-infinite-empire-proof
kind: route
title: "A ghost process in which every adjacent pair has one coin dominates bounded-rate mergers for a universal time; on planar graphs it deletes everything"
target: bounded-merger-rates-never-make-an-infinite-empire
requires: []
---

By a change of the time unit we may assume `r ≤ 1`. All graphs are simple. *Merging* two vertices of a graph means identifying them and removing loops and double edges.

## 1. States and the ghost process

Fix `D ≥ 1`, `R ≥ 1` and a finite set `X`, whose elements are called citizens.

A **state** `σ` is a finite graph `H` whose vertices are called *heads*. Each head `C` has a cluster `cl(C)`, and the clusters are disjoint sets of citizens. Some heads are *locked*. A head is locked if its cluster has at least `R` citizens or if it is marked as *top*. A head that comes from merging with a top head is top.

**Ghost process with parameter `s ∈ (0, 1/D]`.** A policy `π` looks at the state and either stops or picks a head `C` that is not locked and has `N ≤ D` neighbours. Then

* for each neighbour `Z`, with probability `s`, `C` is merged into `Z`: `Z` keeps its name, gets the cluster of `C` and is joined to the neighbours of `C`. We write `σ^Z` for the new state;
* with probability `1 - sN`, `C` is deleted with its cluster. We write `σ^†`.

Each step removes a head, so the process ends. Let `Y` be the number of citizens in the clusters of the heads that are present at the end (locked or not). Put

`V(σ, s) = min_π E^π_s[Y]`.

There are finitely many policies, and mixing them at random does not lower the minimum. By dynamic programming there is, for each `s`, one policy that is optimal from every state. `V(σ, ·)` is a minimum of finitely many polynomials. Locked heads are never picked, so

(1) `V(σ, s) ≥` number of citizens in locked clusters of `σ`.

**Lemma 1 (monotonicity).** Write `σ ≼ σ'` if the heads of `σ` are among the heads of `σ'`, and for these heads the edges, the clusters and the locks of `σ` are contained in those of `σ'`. Then `V(σ, s) ≤ V(σ', s)`.

*Proof.* Let `π'` be optimal for `σ'`. We run it on `σ'` and imitate it on `σ` so that `≼` is kept. Let `π'` pick `C`.

* `C` is not a head of `σ`. We do nothing in `σ`. In `σ'`, merging `C` into some `Z` only adds edges and citizens to `Z`, and deleting `C` does not touch heads of `σ`.
* `C` is a head of `σ`. It is not locked there, and its neighbours in `σ` are among those in `σ'`, so we may pick it. If in `σ'` it goes to a common neighbour `Z`, it does the same in `σ`. Otherwise it is deleted in `σ`. This gives each neighbour in `σ` probability `s`, as required, and `≼` is kept in all cases.

At the end the citizens present in `σ` are also present in `σ'`. ∎

In particular `V(σ^†, s) ≤ V(σ^Z, s)`.

**Lemma 2 (all mergers together cost at most the derivative).** For a pair `A, B` of heads let `σ/AB` be the state after merging them. Then for almost every `s ∈ (0, 1/D)`

(2) `Σ_{AB} (V(σ/AB, s) - V(σ, s))^+ ≤ ∂_s V(σ, s)`,

where the sum is over the adjacent pairs with at least one head not locked. If `A` and `B` are both locked, adjacent or not, then `V(σ/AB, s) ≤ V(σ, s)`.

*Proof.* Let `π` be optimal at `s` from every state, `f(ρ) = E^π_s[Y | start in ρ] = V(ρ, s)`. Let `σ_i` be the state before step `i`, `C_i` the head picked at step `i`, and `N(C_i)` its neighbours.

*The derivative.* From `f(ρ) = Σ_Z s f(ρ^Z) + (1 - sN) f(ρ^†)`, by differentiation and iteration,

(3) `∂_s E^π_s[Y] = E^π_s Σ_i Σ_{Z ∈ N(C_i)} (f(σ_i^Z) - f(σ_i^†))`,

and all terms are `≥ 0` by Lemma 1. For `s' < s` we have `V(σ, s') ≤ E^π_{s'}[Y]` with equality at `s`, so at points where `V(σ, ·)` is differentiable `∂_s V(σ, s) ≥ ∂_s E^π_s[Y]`.

*One pair.* Let `A, B` be heads of `σ`. Let `τ` be the first step at which `π` picks `A` or `B`, and `τ = ∞` if this never happens. Suppose first that `A` and `B` are adjacent. Until step `τ` both are heads, and they stay adjacent. So at step `τ` the other one of the two, call it `Z*`, is a neighbour of the picked head. Change the law of the ghost process in one place only: at step `τ` the picked head goes to `Z*` with probability 1. Let `Q_AB` be the mean of `Y` under the changed law. We claim

(4) `V(σ/AB, s) ≤ Q_AB`.

To see this, run the ghost process from `σ` with the changed law, and beside it a ghost process from `σ/AB`, whose merged head we call `*`. We keep the relation `σ̃_i ≼ σ_i/AB` for `i ≤ τ`, where `σ̃` is the second process.

* Before `τ`, let `π` pick `C ≠ A, B`. If `C` is a head of `σ̃`, we pick it there; its degree is not larger. If `C` goes to `A` and `*` is a neighbour of `C` in `σ̃`, then `C` goes to `*`. If `C` is adjacent to both `A` and `B` and goes to `B`, then `C` is deleted in `σ̃`. If `C` is adjacent only to `B`, then `B` plays the part of `A`. All other cases are as in Lemma 1. So `*` is chosen with probability exactly `s`, and the relation is kept. If `C` is not a head of `σ̃`, we do nothing there.
* At `τ` we do nothing in `σ̃`. In the first process the picked head joins `Z*`, and the state becomes `σ_τ/AB`.
* After `τ` we go on as in Lemma 1.
* If `τ = ∞`, both `A` and `B` are present at the end, and so are all their citizens.

The head `*` may be locked in `σ̃` although `A` and `B` are not locked. This does no harm, since we never pick `*` before `τ`, and after `τ` the head `Z*` has the whole cluster and is locked too. In all cases `Y` is at most as large in the second process as in the first. This proves (4).

By (4), and since `f(σ_τ) ≥ f(σ_τ^†)` by Lemma 1,

`V(σ/AB, s) - V(σ, s) ≤ Q_AB - E^π_s[Y] = E[1_{τ<∞} (f(σ_τ^{Z*}) - f(σ_τ))] ≤ E[1_{τ<∞} (f(σ_τ^{Z*}) - f(σ_τ^†))]`.

The last expression is the mean of one of the terms in (3), the one with `{C_i, Z} = {A, B}`. **Different pairs belong to different terms**, since a term `(i, Z)` determines the pair `{C_i, Z}`. Summing over the pairs gives (2).

If `A` and `B` are both locked, then `τ = ∞`, the changed law is the old one, and the same coupling works without adjacency. It gives `V(σ/AB, s) ≤ V(σ, s)`. ∎

**Proposition 3.** Let `(σ_t)` be a random process of states with finitely many jumps, each of one of two kinds: (a) two adjacent heads, not both locked, merge, and each such pair does so with intensity at most 1; (b) two locked heads merge, in any way. Let `0 < s_0 ≤ 1/D`. Then for `0 ≤ t < s_0`

`E[number of citizens in locked clusters of σ_t] ≤ V(σ_0, s_0)`.

*Proof.* Consider `φ_t = V(σ_t, s_0 - t)`. Between jumps it changes at speed `-∂_s V`. The jumps of kind (a) contribute at most `Σ_{AB} (V(σ/AB) - V(σ))^+` to the drift, and those of kind (b) at most 0. By Lemma 2 the total drift is at most 0, so `E φ_t ≤ φ_0`. Now use (1). ∎

Part C of the claim is Proposition 3 without top heads.

*Check on the smallest case.* `G` is one edge, `R = 2`. Picking one end gives `V = 2s`. The real process has mean `2(1 - e^(-t))`, which is below `2 s_0` for `t < s_0`.

## 2. The ghost process on a stationary planar graph

From now on `D = 12` and `s_0 = 1/24`, so a picked head is deleted with probability at least `1 - 12 s_0 = 1/2`.

Let `Π` be a random partition of the cells into finite empires, stationary under the lattice. An empire is a union of cells that is connected through common boundary pieces. Let `G` be the graph of adjacent empires. It is locally finite, since an empire consists of finitely many bounded cells. It is planar, since it is a minor of the planar dual graph of the cells.

**The rule.** Start with `H_0 = G`. The cluster of an empire is the set of its cells. In stage `j = 1, 2, ...` give the heads of `H_{j-1}` independent uniform labels. Let `L_j` be the set of heads with at most 12 neighbours, and `T_j` the set of those `C ∈ L_j` whose label is larger than the labels of all their neighbours in `L_j`. No two elements of `T_j` are adjacent. Pick all elements of `T_j`, each with its own coins. The order does not matter: when `C ∈ T_j` is merged into a neighbour or deleted, the neighbours and the cluster of another `C' ∈ T_j` do not change. The result is `H_j`, again locally finite and planar, and its law is stationary.

Everything in the first `J` stages is local: what happens to a cell `x` is determined by the labels, the coins and the graph `G` within a distance `ρ_J` from the empire of `x`, where `ρ_J` depends only on `J`. Indeed, in one stage a head absorbs only neighbours, so distance 1 in `H_j` is distance at most 3 in `H_{j-1}`, and one stage looks at distance at most 2.

**Lemma 4.** Let `α_J` be the probability that the cell of the origin is not deleted in the first `J` stages. Then `α_J → 0`.

*Proof.* Each head keeps the name of an empire of `Π`. Give each empire the position of its first cell in a fixed order that is invariant under translations. Let `h_j` be the mean number of heads of `H_j` with position in a fundamental domain of the lattice. It is finite.

*Mean degree.* The sum of the degrees in `H_j` of the heads with position in the fundamental domain has mean at most `6 h_j`. To prove this, note first that this mean is finite: the degree of a head is at most the sum of the degrees of its cells in the graph of cells, and by stationarity the mean of this sum per fundamental domain is at most the mean number of pairs (cell, neighbouring cell) per domain, which is finite by Euler's formula. Now take the heads with position in a large box. They span a finite planar graph, which has at most 3 times as many edges as vertices. The mean number of pairs (head in the box, neighbour with position outside) is of smaller order than the area of the box, by dominated convergence, since the mean degree is finite. Dividing by the area gives the claim.

*Decay.* So the heads with at least 13 neighbours have density at most `(6/13) h_j`, and `L_{j+1}` has density at least `(7/13) h_j`. Given `H_j`, an element of `L_{j+1}` is in `T_{j+1}` with probability at least 1/13. All picked heads disappear. Hence `h_{j+1} ≤ (1 - 7/169) h_j`, and `h_j → 0`.

*Conclusion.* Follow the head of the cell of the origin through the stages. Each time this head is picked, the cell is deleted with probability at least 1/2, whatever happened before. So almost surely it is not picked infinitely often without a deletion. If the cell is never deleted, then its head is the same empire `A` from some stage on, and `A` is a head of every `H_j`. The empires with this property have density at most `lim h_j = 0`, so there are none. ∎

## 3. Proof of A

**What is assumed about the process.** The law of the process is stationary under the lattice, and empires only grow. As long as an empire `A` is finite, it changes only by merging with an adjacent empire. For each cell `b` outside `A`, the event that `A` merges with the empire of `b` has intensity at most 1, given the past. Nothing is assumed about infinite empires, should there be any.

**Proposition 5.** If all empires are finite at time `T`, then for `0 ≤ t < s_0` almost surely all empires are finite at time `T + t`.

*Proof.* Let `W` be a large box, and let the citizens be the cells in `W`. Consider the empires at time `T`. Those that contain a cell not contained in `W` are *top*. The heads of `σ_0` are the empires without such a cell, and the top empires adjacent to them. These are finitely many. The cluster of a head is the set of its cells in `W`. Edges between two top heads are left out.

For `t ≥ 0`, let `σ_t` be the state in which heads that lie in the same empire at time `T + t` are merged.

(6) *Let `E` be an empire at time `T + t` that contains a head of `σ_0` which is not top, and also a cell not contained in `W`. Then `E` contains a top head of `σ_0`.* Indeed `E` is a union of empires of time `T`, and these form a connected set in the graph of that time. One of them is the given head, and another one is top. On a path between them inside `E`, the first top empire is adjacent to an empire that is not top, so it is a head of `σ_0`.

By (6), an empire at time `T + t` that contains a head of `σ_0` but no top head consists of cells in `W`. It is finite, and each of its neighbours contains a head of `σ_0`. So `σ_t` changes only in the two ways allowed in Proposition 3. Two top heads may also become one because of mergers outside `W`; this is kind (b). Edges between locked heads play no role in the ghost process.

Let `x` be a cell in `W` whose empire at time `T + t` is infinite. Then this empire contains a cell outside `W`. By (6), `x` was in a top empire already at time `T`, or it is in the cluster of a top head of `σ_t`. Let `b_W` be the number of cells in `W` that lie in top empires at time `T`. Then by Proposition 3, applied given the past up to `T`,

(5) `E[number of cells in W with an infinite empire at time T + t] ≤ E b_W + E V(σ_0, s_0)`.

We bound `V(σ_0, s_0)` with the policy that performs the first `J` stages of the rule in section 2, without picking locked heads, and then stops. Couple it with the unrestricted rule on the whole graph `G` by the same labels and coins. For a cell `x`, the two agree as long as no locked head comes within distance `ρ_J` of the empire of `x`. So the probability that `x` is present at the end is at most `α_J + p(x)`, where `p(x)` is the probability that, in the unrestricted rule, some head within this distance has at least `R` cells at some stage `≤ J`, or that a top empire is within this distance at time `T`.

Divide (5) by the area of `W`, and let first `W` grow, then `R → ∞`, then `J → ∞`. Since all empires are finite at time `T`, the ball of radius `ρ_J` around the empire of a given cell contains finitely many empires, all finite. So a cell chosen at random in `W` has a top empire within this distance with a probability that tends to 0 as `W` grows. Likewise the clusters that occur near it in the first `J` stages are finite, so the part of `p(x)` that comes from `R` tends to 0 as `R → ∞`. The same argument gives `E b_W = o(area of W)`. (If the number of cells per fundamental domain is random, use that it has a finite mean, so that these limits hold for the mean number of cells.) What remains is a constant times `α_J`, which tends to 0 by Lemma 4. Here `α_J` is taken for the typical cell, that is, for the mean number of cells per fundamental domain that are not deleted; the proof of Lemma 4 is the same.

So the density of cells in infinite empires at time `T + t` is 0, and by stationarity there is no such cell. ∎

Start with `T = 0`, where the empires are single cells. Apply Proposition 5 with `t = s_0/2` again and again. The law at each of these times is stationary and all empires are finite, so the induction goes on, and it reaches every time in finitely many steps because `s_0` does not depend on `Π`. This proves A. ∎

## 4. Proof of B

Let `P_n` be the law on the torus `(Z/nZ)^2`. We show by induction over `k` that the size of the empire of the cell 0 is tight in `n` at time `k s_0/2`. Since empires grow, this gives B. For `k = 0` it is clear.

Suppose it is true at time `T = k s_0/2` and false at time `T + s_0/2`. Then there are `ε > 0`, `n_i → ∞` and `R_i → ∞` such that the empire of 0 has at least `R_i` cells at the later time with `P_{n_i}`-probability at least `ε`. By tightness and stationarity we may pass to a subsequence along which the partitions at time `T` converge locally in law to a stationary random partition `Π` of `Z^2` into finite connected empires. That a finite empire lies in a given window without touching its border can be seen in the window, so balls in the graph of empires converge as well.

Apply Proposition 3 on the torus, without top heads, with a fixed `R ≤ R_i`, and use the policy of `J` stages. By stationarity on the torus

`ε ≤ P_{n_i}(empire of 0 has at least R cells at time T + s_0/2) ≤ P_{n_i}(0 is present after J stages)`.

As in section 3, the right side is at most the probability that 0 is present after `J` stages of the unrestricted rule, plus the probability that a head with at least `R` cells comes within distance `ρ_J` in these stages. Both are local, so for `i → ∞` they converge to the same probabilities for `Π`. The first is `α_J(Π)`. Choose `J` so large that it is below `ε/3`, then `R` so large that the second is below `ε/3`. This is a contradiction. ∎

## 5. Where the hypotheses are used

* **Bounded rates**: only in Proposition 3, kind (a).
* **Planarity**: only in Lemma 4, through "mean degree at most 6 for the graph and for all graphs that come from it by merging and deleting".
* **Amenability of the plane**: in Lemma 4 (the border of a large box is negligible) and in section 3. It is needed. On the regular tree of degree 3 mergers at rate 1 are bond percolation, which has an infinite cluster after time `log 2`.
