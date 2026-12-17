---
rg: 2
id: rate-one-can-percolate-at-once-in-space-proof
kind: route
title: "Kingman's coalescent on cliques of quickly growing size, and thin threads that carry these cliques in space"
target: rate-one-can-percolate-at-once-in-space
requires: []
---

A *process with rate 1* on a graph `G` is a random process of partitions of the vertices into connected sets (*regions*). At time 0 all regions are single vertices. Any two adjacent regions merge at rate 1, and nothing else happens. On an infinite graph we do not construct such a process. What we show holds for each one, and there is a version for finite graphs.

## 1. Cliques

**Lemma 1.** Let `Q` be a finite set of vertices of `G`, any two of them adjacent. Then the partition of `Q` that is induced by the regions is Kingman's coalescent: it starts from singletons, and any two of its classes merge at rate 1, independently of everything else.

*Proof.* Two different regions that meet `Q` are adjacent, since each contains a vertex of `Q`. So they merge at rate 1. The induced partition changes only in this way: a merger with a region that does not meet `Q` leaves it as it is. ∎

Let `ν(t)` be the number of classes at time `t`, and `f = E ν`. Then `f' = -E[ν(ν-1)]/2 ≤ -f(f-1)/2`. So `g = 1 - 1/f` satisfies `g' ≤ -g/2`, hence `g(t) ≤ e^{-t/2}` and

(1) `E ν(t) ≤ c_t := 1/(1 - e^{-t/2})` for all `t > 0`, for every size of `Q`.

**Lemma 2.** Let `x` be a vertex that is adjacent to all vertices of a clique `Q` of size `P`, `x ∉ Q`. The probability that the region of `x` does not meet `Q` at time `t` is at most `c_t/(P+1)`.

*Proof.* `Q ∪ {x}` is a clique. If the region of `x` does not meet `Q`, then `{x}` is a class of the induced partition. By Lemma 1 this has the same probability for all `P+1` vertices of the clique. So it is `1/(P+1)` times the mean number of classes with one element, which is at most `c_t`. ∎

**Proposition 3.** Let `Q_1, Q_2, ...` be disjoint finite cliques in `G` with sizes `P_1, P_2, ...`, such that each vertex of `Q_k` is adjacent to all vertices of `Q_{k+1}`, and `Σ_k P_k/P_{k+1} < ∞`. Then in each process with rate 1 on `G` there is almost surely an infinite region at every time `t > 0`.

*Proof.* Let `t > 0`. By Lemma 2 the probability that some vertex of `Q_k` has a region that does not meet `Q_{k+1}` at time `t` is at most `c_t P_k/P_{k+1}`. By Borel and Cantelli there is almost surely a `k_0` such that for all `k ≥ k_0` every region that meets `Q_k` also meets `Q_{k+1}`. So a region that meets `Q_{k_0}` meets all later `Q_k`, and it is infinite. This holds almost surely for all rational `t > 0` at once. Between them regions only grow. ∎

*Rates of infinite regions.* The theorem for the plane assumes nothing about the rates of infinite regions, and here, too, it is enough that two adjacent regions merge at rate 1 as long as all regions are finite. Up to the first time with an infinite region all rates are then 1. After it let the partition of each `Q_k ∪ Q_{k+1}` go on as Kingman's coalescent with new clocks. The bounds of Lemma 2 hold for the partitions continued in this way. So on the event that all regions are finite at time `t`, the proof above gives an infinite region at time `t`. Hence this event has probability 0.

*Finite version.* Let `V` be a finite set of vertices that contains `Q_k, ..., Q_n`. In the process on the graph induced on `V`, with probability at least `1 - c_t Σ_{j ≥ k} P_j/P_{j+1}`, every region that meets `Q_k` at time `t` meets all of `Q_k, ..., Q_n`. The bound does not depend on `n` or `V`.

## 2. A stationary partition of space

Let `P_k = L_k = 2^{k^2}` for `k ≥ 1`, and `L_0 = 1`. Then `Σ_k P_k/P_{k+1} < ∞`, and `L_{k-1}` divides `L_k`.

**Cubes.** Let `𝒢_0` be the partition of `R^3` into the unit cubes with corners in `Z^3`. Let `𝒢_1, 𝒢_2, ...` be partitions into cubes of side `L_k` with corners in `Z^3`, each cube of `𝒢_k` a union of cubes of `𝒢_{k-1}`, chosen at random such that the whole sequence is stationary under `Z^3` (given `𝒢_{k-1}`, all `(L_k/L_{k-1})^3` possible `𝒢_k` are equally likely). Let `B_k` be the cube of `𝒢_k` that contains the unit cube `[0,1)^3`. The probability that `B_k` does not contain all points at distance at most `r` from it is at most `6(r+1)/L_k`. This is summable, so the `B_k` exhaust `R^3` almost surely.

**Corridors.** The *corner cube* of a cube `B` is the unit cube in `B` with the smallest coordinates. For `B ∈ 𝒢_k`, `k ≥ 1`, let `Γ_B` be the union of all unit cubes in `B` for which at least two of the three coordinates, relative to the corner cube of `B`, are multiples of `L_{k-1}`. `Γ_B` is connected through common faces, and it contains the corner cubes of `B` and of all its *children*, the cubes of `𝒢_{k-1}` in `B`. The probability that a given unit cube lies in a corridor of level `k` is at most `3/L_{k-1}^2`. The sum over `k` is finite, so almost surely each unit cube lies in the corridors of finitely many levels only.

**Threads.** For each `k ≥ 1` and `B ∈ 𝒢_k` we choose a set `Q(B)` of `P_k` *threads*. A thread is a thin closed tube around a finite tree of straight pieces. It runs in the interior of `Γ_B` and passes from cube to cube through the interiors of common faces. We can choose the threads such that

* each thread of `Q(B)` goes through all unit cubes of `Γ_B`;
* any two threads have disjoint interiors, and they touch only where this is said now;
* in the corner cube of `B` any two threads of `Q(B)` touch, along a piece of surface of positive area;
* if `k ≥ 2`, then in the corner cube of each child `B'` of `B` each thread of `Q(B)` touches each thread of `Q(B')` in the same way.

This is possible, one unit cube after the other. Each unit cube has to hold only finitely many threads. For each common face of two cubes we choose disjoint small discs, one for each thread that has to pass. In the open cube we join the discs of each thread by a tree. In space, finitely many trees can be made disjoint by small shifts. For each pair that has to touch we then add a thin branch from one tube to the surface of the other, which avoids all others. This is always possible: the tubes, also after some of them touch, together form a thickened finite graph, and the complement of such a graph in a cube is connected. All this depends only on the position of the unit cube in the cubes of the levels in question. We fix one choice for each of these countably many situations, with discs that match on both sides of each face. So the pattern stays stationary.

**The partition.** The cells are all threads, and for each unit cube the closure of what the threads leave of it. The rest of a unit cube is connected, since only a thickened finite graph is taken out. (Tubes may meet the boundary of the cube only in the discs.) All cells are bounded, and each bounded set meets only finitely many cells. So each cell has finitely many neighbours. The mean number of cells per unit volume is `1 + Σ_k P_k/L_k^3 < ∞`. The mean number of adjacent pairs per unit volume is finite as well: at most `1/(2L_k)` within the cliques of level `k`, `L_k/L_{k-1}^2 = 2^{-k^2+4k-2}` between the cliques of levels `k` and `k-1`, at most 3 times this number between threads of level `k` and the rests of unit cubes, and at most 3 between these rests. So an infinite mean number of neighbours at the start is not what makes the difference to the plane. The partition is stationary under `Z^3`. (With a uniform random shift by a vector in `[0,1)^3` it is stationary under `R^3`.)

## 3. End of the proof

The threads in `Q(B_k)` are pairwise adjacent, and `B_k` is a child of `B_{k+1}`, so each thread in `Q(B_k)` is adjacent to all threads in `Q(B_{k+1})`. By Proposition 3, with `Q_k = Q(B_k)`, there is almost surely an infinite region at every time `t > 0`. ∎

*Finite volume.* For the cells that meet a large ball around 0 the finite version of Proposition 3 gives the same with bounds that do not depend on the size of the ball: for all `t, δ > 0` there is `k` such that with probability at least `1 - δ` all regions that meet `Q(B_k)` at time `t` also meet `Q(B_n)`, if the ball contains `B_n`. In the plane, by part A of the theorem in `bounded-merger-rates-never-make-an-infinite-empire`, all regions are finite at every time, for every stationary partition into bounded cells with a finite mean number of cells per unit area.

*Where the plane is different.* A planar graph has no clique of five vertices. In the proof for the plane this enters through the mean number of neighbours, which stays below 6 for ever.
