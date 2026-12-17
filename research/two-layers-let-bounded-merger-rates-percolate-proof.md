---
rg: 2
id: two-layers-let-bounded-merger-rates-percolate-proof
kind: route
title: "Crosses made of crosses: in each step the number of mutually adjacent clusters per box doubles, and the time needed halves"
target: two-layers-let-bounded-merger-rates-percolate
requires: []
---

## 1. Statement

`G = Z^2 × {0,1}` with nearest-neighbour edges: two square lattices on top of each other, called the *lower* and the *upper* layer. At time 0 every vertex is a cluster. Two clusters are adjacent if an edge joins them. Adjacent clusters `A, B` merge at an intensity `r_t(A,B)`.

**Theorem.** There is a rule for the intensities with the following properties. All `r_t(A,B)` are 0 or 1; they depend on the past and on a random grid that is chosen at time 0. The process is stationary under the translations by `Z^2`. The cluster of a given vertex is infinite at time 100 with probability at least `1/2`.

The same holds in `Z^d` for every `d ≥ 3`: cut `Z^d` into copies of `G` by pairing the values `2j + e, 2j + 1 + e` of the third coordinate, with `e` uniformly random in `{0,1}`, fix the other coordinates, and let clusters merge only inside the copies. Different copies use independent grids and independent clocks. So the process is stationary under all translations of `Z^d`.

**Constants.** `ρ = 48`, `P_0 = 1000`, `P_k = 2^k P_0`, `μ_k = P_k/20`, `L_0 = 3P_0`, `L_{k+1} = ρL_k`,

`t_0 = log(18 P_0^6)`, `t_{k+1} = t_k + δ_k`, `δ_k = 2400 log P_k / P_k`, `T = lim t_k`.

We have `t_0 < 45` and `Σ δ_k = 2.4 Σ_k 2^-k (log 1000 + k log 2) < 37`. So `T < 100`.

**Grids.** For each `k ≥ 0` the plane `Z^2` is divided into squares of side `L_k`, and each square of level `k+1` consists of `ρ^2` squares of level `k`. The rows and the columns of the squares of level 0 are numbered modulo 3. As 3 divides `ρ`, the grids of levels `0, ..., K` with these numbers have period `L_K` for `K ≥ 1`. We translate them by a uniformly random vector of `(Z/L_K Z)^2`. The laws for different `K` are consistent, so this defines a stationary system of grids for all levels. The *index distance* of two squares of the same level is the maximum of the differences of their row numbers and of their column numbers. *Neighbours* are squares with a common side.

## 2. What is constructed

At time `t_k` every square `s` of level `k` is *good* or *bad*. A good square has a set `𝒩(s)` of clusters, its *names*, such that

* **(A)** `|𝒩(s)| ≥ P_k`;
* **(B)** if `s` and `s'` are good, and `s' = s` or `s'` is a neighbour of `s`, then any two different clusters `A ∈ 𝒩(s)`, `A' ∈ 𝒩(s')` are adjacent;
* **(C)** for different squares the sets `𝒩(s)` are disjoint.

**Level 0.** Let `s` be a square of level 0 in column `p` and row `q` (numbers modulo 3), and `0 ≤ i < P_0`. The *planned set* `N(s,i)` consists of

* in the lower layer: a horizontal segment of length `3L_0`, through `s` and its left and right neighbour, in the line of `s` with number `3i + p`;
* in the upper layer: a vertical segment of length `3L_0`, through `s` and its lower and upper neighbour, in the column of `s` with number `3i + q`.

(Lines and columns of a square are numbered from 0 to `L_0 - 1 = 3P_0 - 1`.) In a given line the number determines `i` and `p`, and the segments of the squares of columns `≡ p` modulo 3 divide the line. So the planned sets form a partition of `G`. The two segments of `N(s,i)` cross in `s`, and there they are joined by one vertical edge. So `N(s,i)` is a tree with `6L_0 = 18P_0` vertices. If `j ≠ i`, the lower segment of `N(s,i)` crosses the upper segment of `N(s,j)` in `s`. If `s'` is the right neighbour of `s`, the lower segment of `N(s,i)` crosses the upper segment of `N(s',j)` in `s'`, for all `i, j`. If `s'` is the upper neighbour, the upper segment of `N(s,i)` crosses the lower segment of `N(s',j)` in `s'`. At every crossing there is a vertical edge. So all these pairs of planned sets are adjacent.

Up to time `t_0` two adjacent clusters merge at rate 1 if they are contained in the same planned set, and at rate 0 otherwise. As planned sets are trees, their edges are used at independent exponential times. We call `s` good if at time `t_0` each `N(s,i)` is one cluster; these are then the names of `s`. (A), (B) and (C) hold, and

`P(s is bad) ≤ P_0 · 18P_0 · e^{-t_0} = P_0^-4`,

independently for different `s`.

**Crosses.** Let `w` be a square of level `k+1` and `1 ≤ a ≤ ρ`. The *cross* `S(w,a)` consists of these squares of level `k`: those in the `a`-th row of `w`, and in the same row in the left and the right neighbour of `w`; and those in the `a`-th column of `w`, and in the same column in the lower and the upper neighbour of `w`. It has `6ρ - 1` elements. Its centre is the square in row `a` and column `a` of `w`. Any other element is joined to the centre by a chain of neighbours in the cross. As for the planned sets:

* **(D)** `S(w,a) ∩ S(w',b)` is not empty if `w' = w` or if `w'` is a neighbour of `w`, for all `a, b`.
* **(E)** Every square of level `k` belongs to at most 6 crosses, 3 by its row and 3 by its column.

A cross is *open* if all its squares are good. For each good `s` we divide `𝒩(s)` into 6 parts with at least `⌊P_k/6⌋ ≥ P_k/7` elements, one for each cross that contains `s`. The part for `S(w,a)` is called `𝒩(s; w,a)`. (All choices of this kind are made by a fixed rule that is invariant under translations.)

**From level `k` to level `k+1`, first half: `t_k ≤ t < t_k + δ_k/2`.** Each open cross `S(w,a)` with centre `c` builds `μ_k` *copies*. Each copy begins as an element of `𝒩(c; w,a)`, different copies with different elements. A copy that contains a name from `𝒩(s; w,a)` is said to have *reached* `s`. Names that belong to no copy are *unused*. The rule is:

> A copy `X` of `S(w,a)` and an unused name `A ∈ 𝒩(s; w,a)` merge at rate 1 if `X` has not reached `s` but has reached a neighbour of `s` in the cross. All other rates are 0.

`X` and `A` are adjacent by (B), since `X` contains a name of a neighbour of `s`. After the merger `A` is used. A copy is *complete* when it has reached all squares of its cross. A square `w` of level `k+1` is **good** if at least 40 of its crosses are open, and at time `t_k + δ_k/2` all copies of all its open crosses are complete.

**Second half: `t_k + δ_k/2 ≤ t < t_{k+1}`.** The complete copies of the open crosses of good squares `w` are called *final*. All other clusters that contain a name of level `k` are called *leftovers*. The rule is:

> A leftover `Y` and a final copy `X` merge at rate 1 if there is a square `s` of level `k` such that both contained a name of `s` at time `t_k + δ_k/2`. All other rates are 0.

By (B) with `s' = s` these pairs are adjacent. The cluster after the merger counts as the final copy `X`. So final copies never merge with each other.

At time `t_{k+1}` the names of a good square `w` are its final copies. **(A)** holds, since there are at least `40 μ_k = 2P_k = P_{k+1}` of them. **(C)** is clear. **(B)**: let `X`, `X'` be different final copies of crosses of `w` and `w'`, where `w' = w` or `w'` is a neighbour. By (D) their crosses have a common square `s`. Both have reached `s`, with different names, and these are adjacent by (B) for level `k`.

On each interval `[t_k, t_{k+1})` the process falls into finite pieces that do not influence each other. In the first half each cross uses only its own copies and its own names. In the second half the possible partners of a leftover are finitely many final copies, fixed at time `t_k + δ_k/2`; the leftover joins the one whose clock rings first, and leftovers never merge with each other. So the process is well defined up to time `T`, and at time `T` we take the union of the growing clusters. All rules are invariant under translations, so the process is stationary.

## 3. Bad squares are rare

**Lemma 1.** Let `W` be a finite set of squares of level `k` with mutual index distances at least 4. Then `P(all w ∈ W are bad) ≤ P_k^{-4|W|}`.

*Proof.* For `k = 0` this was shown above. Suppose it holds for `k`, and let `W` be such a set of level `k+1`. For `w ∈ W` let `Π(w)` be the block of `3 × 3` squares of level `k+1` around `w`. It contains all crosses of `w`, and it consists of `9ρ^2` squares of level `k`.

*If `w` is bad, then (α) `Π(w)` contains two bad squares of level `k` with index distance at least 4, or (β) some copy of an open cross of `w` is not complete at time `t_k + δ_k/2`.* Indeed, if (α) does not hold, all bad squares in `Π(w)` lie in at most 4 rows and at most 4 columns. A square belongs to `S(w,a)` only if `a` is the number of its row or of its column. So at most 8 crosses of `w` are not open, and at least `ρ - 8 = 40` are open.

*(β), given the past up to `t_k`.* Consider one copy of an open cross. As long as it is not complete, there is a square `s` of the cross that it has not reached although it has reached a neighbour. Each copy uses at most one element of `𝒩(s; w,a)`, so at least `P_k/7 - P_k/20 ≥ P_k/12` of them are unused. So the copy makes its next merger at rate at least `P_k/12`. It needs `6ρ - 2 < 288` mergers. Let `λ = (P_k/12)(δ_k/2) = 100 log P_k`. Then `288 ≤ λ/2`, and the probability that the copy is not complete in time is at most `P(Poisson(λ) < λ/2) ≤ e^{-λ/8} = P_k^{-12.5}`. There are at most `ρ μ_k ≤ 3P_k` copies for `w`, so (β) has conditional probability at most `P_k^{-11}`. Each cross uses only its own copies and its own names, and different `w` have different crosses. So given the past up to `t_k` these events are independent for different `w`.

*Together.* For different `w, w' ∈ W` the blocks `Π(w)` and `Π(w')` are separated by at least one row or column of squares of level `k+1`. So squares of level `k` in different blocks have index distance more than `ρ ≥ 4`, and pairs as in (α) for several `w` form a set to which the lemma for `k` applies. Summing over the set of those `w` for which (α) holds, and over the pairs,

`P(all w ∈ W are bad) ≤ ( (81ρ^4/2) P_k^-8 + P_k^-11 )^{|W|} ≤ ( P_k^-4/16 )^{|W|} = P_{k+1}^{-4|W|}`,

because `(81ρ^4/2) P_k^-4 ≤ 2.2 · 10^8 · 10^-12 < 1/32`. ∎

## 4. A given vertex takes part at all levels

**Lemma 2.** A name of a square `s` of level `k` is contained in the squares of level `k` (both layers) with index distance at most 10 from `s`.

*Proof.* This is clear for `k = 0`. Suppose that it holds for `k`. Since `10 < ρ`, a copy of a cross of `w`, before the second half, is contained in the squares of level `k+1` with index distance at most 2 from `w`. So every leftover, too, is contained in a block of `5 × 5` squares of level `k+1`. (If it is a single name of level `k`, this is clear as well.) In the second half a final copy of `w` is united only with leftovers that contain a name of a square `s` of its cross. They contain cells at index distance at most 2 from `w`, so they stay within distance `2 + 4 < 10`. ∎

Let `D_k` be the event that at time `t_k` the cluster of the vertex 0 is a name of a good square of level `k`.

**Lemma 3.** `P(D_k for all k ≥ 0) ≥ 1/2`.

*Proof.* The vertex 0 lies in one planned set `N(s,i)`, so `P(D_0 fails) ≤ P_0^-4`. Suppose that `D_k` holds: the cluster of 0 at time `t_k` is `A ∈ 𝒩(s)`. Let `w` be the square of level `k+1` that contains `s`, and `a` the number of the row of `s` in `w`. Suppose that `w` is good and `S(w,a)` is open. Then the `μ_k` copies of `S(w,a)` are final, and all of them have reached `s`. After the first half the cluster of 0 is a final copy itself, and then `D_{k+1}` holds; or it is a leftover that contains a name of `s`. In the second case it merges with final copies at rate at least `μ_k`, and the probability that this has not happened at time `t_{k+1}` is at most `exp(-μ_k δ_k/2) = P_k^-60`.

By Lemma 2, `s` is one of the at most `21^2 = 441` squares with index distance at most 10 from the square that contains 0. By Lemma 1 for single squares, the probability that for one of them `w` is bad or `S(w,a)` is not open is at most `441 (P_{k+1}^-4 + 6ρ P_k^-4)`. So

`P(D_k holds and D_{k+1} fails) ≤ 2 · 10^5 P_k^-4`.

The sum over `k`, together with `P_0^-4`, is less than `1/2`. (It is even less than `10^-6`.) ∎

**End of the proof.** A name of level `k+1` contains at least `6ρ - 1` names of level `k`. So on the event of Lemma 3 the cluster of 0 at time `t_k` has at least `(6ρ - 1)^k` vertices, for every `k`. At time `T < 100` it is infinite. After time `T` all rates can be 0. ∎

## 5. Where two layers are used

Only at level 0: in two layers there are `P_0` disjoint connected sets in one box that are pairwise adjacent, and adjacent to the sets of the neighbouring boxes. In the plane four pairwise adjacent regions are possible, and five are not. So in the plane (A) and (B), with `s' = s`, are impossible for `P_k ≥ 5`, at every level and not only at the first. In the later steps the growth from `P_k` to `2P_k` works in two dimensions: of `ρ^2` squares a cross needs only about `6ρ`, and still any two crosses meet.
