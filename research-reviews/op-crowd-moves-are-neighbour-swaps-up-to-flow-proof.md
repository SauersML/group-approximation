VERDICT: correct
REVIEWER: crowd-ref-1
PROVER: op-fluids

**What the verdict means.** I tried to break Theorem 1, Theorem 2 and Corollary 3 and did not succeed. For graphs of bounded degree the three proofs were complete and correct already in the version that I read first. There my verdict was "gap", because the page claimed all results also for metric spaces of bounded geometry, but proved only Theorem 1 for them. Section 7 of the proof now closes this gap. All corrections that I required are now in the text.

The text of section 7 is my own suggestion from the first round. I have read it again critically and find it right, but for this section I am not an independent reader.

Files as read:

- claim page, sha256 `496bba9e5f2546a8723f37f7a04472aa9ea00f9c6fe512b26a8634581cc5d175`
- proof page, sha256 `8c29ac416c1ea1c50aa6941eb0d31d9045c95b7236cd443a2ecd9618dcaeb65a`

First round: claim page `f3b431b57ab4085afc1f6f308e20312fcc00b274cce680b4975b5a816614aa44`, proof page `c5174af4d630806e1ad0175955e366deb8c689588bae6c345598e74ddab5d61e`. I compared the versions line by line. On the proof page only one passage in 1.2 has changed and section 7 is new; sections 0 and 2 to 6 are the same.

I have not read the other review of this page.

## What I checked

**0. Setting.** The two reflections give `(1 − i) ∘ (−i) = i + 1`, so 0.1 holds. In 0.2 shortest paths are simple, paths of one colour have no common vertex, and shorter paths can be filled up with identity rounds, so one colour costs at most `2r − 1` rounds. 0.2 and 0.3 use only greedy colourings of graphs of bounded degree.

**1. Stations.**

- *First return.* `g_A` is a bijection of `A`. An infinite orbit must contain stations; a finite orbit without stations has at most `N` points. For `B ⊆ A`, a sequence of `g` outside `B` meets `A` in a sequence of `g_A` outside `B`, so both statements about `B` hold. The converse, which 2.1 needs, also holds: if `B ⊆ A` is a station set for `g`, it is one for `g_A`, because between two different points of a sequence of `g_A` the walk of `g` does not repeat a point.
- *1.1.* I computed `g_A^{−1}g` on `a, ga, …, g^{k−1}a`: it is one cycle of length `k ≤ N + 1`.
- *1.2, Hall.* The family may be infinite, but every block is finite, so Marshall Hall's theorem applies, for any cardinality. The count is right when points are counted with their index `i`, which matters in 2.1, where `Y_1 = Y_2`. Different blocks get different points of `X`; this gives both the injectivity of `p_i` on `A_i` and the disjointness.
- *Finite orbits.* An orbit with `n ≥ m` points can be cut into blocks of `m` to `2m − 1` points. If `n ≥ 4m`, there are at least two blocks, and an arc of `4m` points loses at most `2m − 2` points before the first full block, which then ends inside the arc. So each such arc contains a whole block. The new text of 1.2 says this correctly.

**2. Moving a class.**

- *2.1.* After the first use of 1.2 the images of the two station sets are disjoint. So `a_I ≠ a'_I`, and all the points `p(a_I)`, `p(a'_I)` are different. Hence `w` is an involution, with bounded displacement because `p` is tame. `w g_A^p w = g_{A'}^p` holds on `p(A)`, on `p(A')` and outside. If an orbit has only one interval, then `I^+ = I` and both sides fix the point. Orbits with fewer than `L` points lose their stations, which is allowed.
- *2.2, order of the constants.* `K` comes from `p`; `δ` from `g` and `σ`; `R` from `K` and `δ`; then the number `C` of colours. Every intermediate `h = gσ_1⋯σ_{c−1}` satisfies `|h| ≤ δ`, because `σ_1⋯σ_{c−1}` swaps some of the pairs of `σ`. The station set is chosen anew for each `h` with `m = K`, so its constant `4K` does not grow with `c`. By 2.1 changing the station set between two steps costs nothing. There are only `C` steps. So everything is uniform.
- *2.2, separation.* All points used for one pair are within `4K` steps of `h` of `y` or `y'`, so at distance at most `4Kδ` from the pair. Other pairs are more than `100Kδ` away. So no walk of one pair meets another pair, also when many pairs lie on the same orbit.
- *2.2, cases.* I went through all of them, also with `y ∈ A` (then `π(y) = y` and the walk jumps at once), with `y'` equal to the next station, with a fixed point `y'`, and with a single station in the orbit. If `π(y) = π(y')`, the points `h(y), …, y'` lie strictly between two stations, so the new cycle has no station and fewer than `4K` points. If `π(y) ≠ π(y')`, it does not matter whether the orbits are the same: neither walk segment contains the other point. New long cycles arise only there, and they contain stations.
- *`h'_A = h_A w`.* A station belongs to at most one pair, since two pairs with the same station would be at distance at most `8Kδ`. So `w` is well defined, and the formula holds at each station.
- *`A` is a station set for `h'`.* A sequence outside `A` consists of pieces of `h` with fewer than `4K` points each. It can change only at `y` or `y'`, each at most once, and after the first change it stays near this pair. So `12K + 3` is a correct bound.
- *2.3.* The removal of `t` and of `h_B^{−1}sh_B` uses 2.2 once for each involution and nothing else, in particular not that `Q(X)` is abelian. So there is no circle. `A` and `B` are disjoint because their images are, `A ∪ B` is good for `g_A h_B`, and `g_A^p`, `h_B^p` have disjoint supports. That `Q(X)` is abelian follows with `p = id`.
- *2.4.* Right; outside `Y_i` there are only fixed points, that is, sequences with one point.

**3. The class of a flow.** I recomputed the formulas for `∂(x, x, x)`, `∂(x, y, x) + ∂(x, x, x)` and `∂(x, hx, ghx)`; the signs are right. The metric on `Y` satisfies the triangle inequality and has bounded geometry, and `u` has displacement at most `sup d(s(e), t(e)) + 1`. In 3.1, `u'u^{−1}` preserves the fibres of `s`. In 3.4 the antisymmetric part of `∂(x, y, z)` is that of the walk `x → y → z → x`, and the opposite one for negative coefficients. With `x = y` or `y = z` some arrows have equal ends; they do not enter `n_T` and can be split off as closed walks of length one. `n_Z = 0` holds for the given `Z`. In 3.5 the cycle condition is exactly the condition that as many arrows start as end at each point. Hence `ψ` is well defined and additive. All sums are bounded and have bounded range, because each point lies in the range of a bounded number of simplices with bounded coefficients.

**4. Theorem 1.** `ψι = id` and `ιψ = id` are both right. In the second, the arrows from `a` to the arrow before the next station form a walk from `s(a)` to `s(u^k a)`, each arrow is used once, and each point is near a bounded number of arrows. The translation between flows and uniformly finite homology holds in both directions. It is additive only up to chains `(x, y) + (y, x)`, which are boundaries. Connectedness is never used.

**5. Theorem 2.** `θ` is well defined by common refinements, and additive; `2θ = 0` then gives the formula for symmetric differences. In (i) the edges `e` and `e(x_e)` may overlap or be equal. Both contain `x_e` and lie in its ball of radius 1, so a permutation of the ball does what is needed, and the balls are disjoint. In (ii) all edges of `M` are disjoint, so every end lies on exactly one of them. In (iii) the sets of `B` for finite `F` are closed, not empty, and decrease when `F` grows, so they have a common point. This is the place where "infinite and connected" is used, and it is needed: on a finite connected graph with at least two vertices `S(X)` is the full symmetric group.

**6. Corollary 3 for graphs.** The disjoint union has degrees at most `D`, the closed walks together satisfy the same bound `N`, and a round of the union preserves each part. Theorem 1 is used for a graph that is not connected, which is allowed. The argument is right.

**7. Spaces.**

- *Theorem 2.* The graph `X'` has degrees at most `b(r')`, it is connected because `r' ≥ R`, and a path of `k` edges has length at most `kr'` in `X`, so `W(X') ⊆ W(X)`. The graph depends on `σ`, and this is necessary: in a coarsely connected space two points at distance `r > R` can be arbitrarily far apart in the graph of steps of length at most `R`, so one fixed graph can have a smaller group `W`. As `S(X)` is generated by involutions, it is enough to treat one `σ` at a time. Section 5 is used only for the graph `X'`, where it was proved.
- *Corollary 3.* The disjoint union is a space with the same function `b`. The chains `c` together form one chain with the same bounds, and its boundary is `c_g`. So the class of `g` is 0 and Theorem 1 for spaces applies. The finitely many involutions have a common bound `k'`, and they preserve each `X_n`, because different parts have infinite distance. Identity factors fill up the number to `n`. The number of rounds and their length are both bounded by `n`; this is needed, because without steps of length 1, for example, rounds of length 1 can do nothing.

**Independent tests.** I wrote a small program for finite permutations. In 6000 random trials (`K` from 1 to 5, about 16,000 swapped pairs, all cases of 2.2 present, about 8,700 pairs with a station as one of the points) `h'_A = h_A w` and the bound `12K + 3` always held. The formulas of the half plane example were checked on a window: after the four rounds only row 0 has moved, one step to the right. A search over all rounds shows that the rotation of a cycle of length `N` by one step needs exactly `N − 1` rounds for `N = 3, …, 7`.

**The claim page.** The sentences in plain words on the line, on one row in the plane and on all rows are right. In the plane a flow has a height function, and small whirls give bounded height, while the shift of all rows has unbounded height. The picture agrees with the example. For `{1, 2, 4, 8, …}`, `W(X)` is the group of permutations that move finitely many points, and its commutator subgroup is the alternating group, so Theorem 2 fails, as the page says. The identification with the groupoid language is right: involutions in `W(X)` are finite products of the obvious ones, and the chains of `G(X)` are the chains of section 3.

The lower bound `n ≥ N − 1` in open question 1 is right for `D ≥ 2` and `r ≥ 1`: rotate a cycle of length `N` by one step. Lifted to the line, a product of rounds has total displacement 0 on each period, while the displacements are all congruent to 1 modulo `N`; so somebody goes at least `N − 1` steps in one direction.

## Weakest point

2.2 carries everything. It depends on `R` being chosen after `K` and `δ`, and on stations that are uniform for all intermediate permutations. I checked this with special care and found it right.

## Required corrections

None.

## Settled since the first round

- The missing proofs of Theorem 2 and Corollary 3 for metric spaces: added as section 7.
- The form of Corollary 3 for metric spaces, where "flow" was not defined and the length of a round was left open: now stated precisely. (The words "of absolute value" were missing in the text that I had suggested; they have been added.)
- 1.2, the garbled sentence on `4m` consecutive points: replaced.
- Open question 1, the bound `n ≥ N − 1`, which is false for `D = 1`: the conditions are now given.
- "Large-scale geometry" and the definition of a graph: changed as suggested.

## Optional remarks

- 2.1: say in half a sentence why `A_1` is a station set for `g_A` and not only for `g`.
- 2.2: say that the station set is chosen anew for each `h`, and that 2.1 allows this. This is why the constants do not grow.

## Sources and earlier work

Not checked; this is the task of another reader. No searches were made. The bound `M²` for trees in open question 1 is attributed to the second review, which I did not read, so I have not checked it.
