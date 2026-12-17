---
rg: 2
id: osgood-decides-lower-rate-bounds-in-every-dimension-proof
kind: route
title: "Percolation: squaring the scale and counting places with thick dust, now in Z^d. No percolation: a rule that keeps the regions close to the cubes of a growing grid and repairs its own mistakes"
target: osgood-decides-lower-rate-bounds-in-every-dimension
requires: []
---

## 0. Setting and theorem

Let `d ≥ 2`. Cells are the vertices of `Z^d` or of a torus `(Z/nZ)^d`. A *side* is a pair of cells that are nearest neighbours. Regions are finite sets of cells connected through sides; `L(A,B)` is the number of sides between `A` and `B`, and `|A|` the number of cells. So `L(A,B) ≤ 2d min(|A|,|B|)`. Distances are in the maximum norm. Two cells at distance 1 are *-neighbours. `diam(A)` is the smallest `m` such that `A` lies in a cube of `m^d` cells. At time 0 every cell is a region. Two adjacent regions `A, B` merge at intensity `r(A,B)` given the past, and `r` may depend on everything, also on the past. Let `f: [1,∞) → (0,∞)` be nondecreasing and `I(f) = ∫_1^∞ dx/(x f(x))`.

**Theorem.**
* **(a)** If `I(f) < ∞` and `r(A,B) ≥ f(L(A,B))` for all adjacent `A, B`, then almost surely there is an infinite region at some finite time.
* **(b)** If `I(f) = ∞`, there is a rule with finite rates `r(A,B) ≥ f(L(A,B))` for which almost surely all regions are finite at every time. If `f = 1`, the rule can be chosen with `1 ≤ r ≤ K`, where `K` depends only on `d`.

Both parts have versions on tori with bounds that do not depend on the size of the torus. For (a) the grids are only needed in a large box around 0, so the side of the torus need not be a multiple of `ℓ_i`: for every `ε` there is a time `T` such that for every `M` and all large `n` the region of 0 at time `T` has diameter at least `M` with probability at least `1 - ε`. For (b) see the end of section 10.

# Part A: percolation if I(f) < ∞

This is the proof of part (b) of `empires-percolate-iff-the-osgood-integral-is-finite`, written for all dimensions. Only one step used the plane: that the outer border of a region is one closed curve. In its place we use a known fact, whose proof is short.

**(B)** *Let `Â` be a finite connected set of cells with connected complement. The cells outside `Â` that have a common side with `Â` form a *-connected set.*

*Proof* (after Á. Timár, *Boundary-connectivity via graph theory*, Proc. Amer. Math. Soc. 2013). Let `Π` be the set of sides between `Â` and its complement. Suppose `Π` is the disjoint union of `Π_1 ∋ e_1` and `Π_2 ∋ e_2`, and no unit square has sides from both. Since `Â` and its complement are connected, there is a cycle that contains `e_1` and `e_2` and no other element of `Π`. It is a sum modulo 2 of unit squares. Each unit square contains an even number of elements of `Π`, all of them in `Π_1` or all in `Π_2`, so an even number of elements of `Π_1`. So the cycle contains an even number of elements of `Π_1`. But it contains exactly one. So `Π` is connected through unit squares, and the outer cells of two sides of one unit square are equal or *-neighbours. ∎ On a torus we use this for sets that lie in a cube of less than half the side of the torus, and regard them as subsets of `Z^d`.

## 1. Scales

If `L_1, L_2, … ≥ 1` are integers with sum at least `x`, then

(1) `Σ f(L_i) ≥ g(x) := min(f(√x), f(1)√x)`,

since one `L_i` is at least `√x` or there are more than `√x` of them. `g` is nondecreasing and `I(g) ≤ 2 I(f) + 2/f(1) < ∞`.

Let `ℓ_0 = 16^q` be large and `ℓ_{i+1} = ℓ_i^2`. "Large" means larger than a constant that depends only on `d`. Put

`c = 3d+1`, `y_i = ℓ_i^{3/4}`, `x_i = ℓ_i^{1/4}/40`, `H_i = ⌈20d ℓ_i log ℓ_i⌉`, `t_0 = 4ℓ_0^d/f(1)`, `t_{i+1} = t_i + 300d log ℓ_i/g(x_i)`.

Since `log x_i - log x_{i-1} = (1/8) log ℓ_i`, we have `log ℓ_i/g(x_i) ≤ 8 ∫_{x_{i-1}}^{x_i} dx/(x g(x))` for `i ≥ 1`. So `T = lim t_i < ∞`.

Let `ζ` be the first time with an infinite region. We look at the process before `ζ`; all events and quantities at a time `t ≥ ζ` count as empty or 0.

The *dust* `D_i(t)` is the set of cells whose region has diameter less than `ℓ_i` at time `t`. It can only shrink. Let `D_i = D_i(t_i)`, and let `U_i` be the union of the *-connected subsets of `D_i` with diameter at least `y_i`. Take nested grids of cubes of side `ℓ_i`. A cube of level `i` is *bad* if it meets `U_i`. Cubes of level `i` are *separated* if their index distance is at least 10. We prove by induction

**(B_i)** for all `m` and all pairwise separated cubes of level `i`: `P(all m are bad) ≤ ℓ_i^{-cm}`.

*Start.* A bad cube of level 0 contains a cell whose region has diameter less than `ℓ_0` at time `t_0`. Fix cells `z_1, …, z_m` in the cubes. As long as the region of `z_k` has diameter less than `ℓ_0`, it has had fewer than `ℓ_0^d` mergers, and it merges at rate at least `f(1)`. No merger concerns two of these regions. If `N_k(t)` counts the mergers of the region of `z_k`, then the product of the `exp(-N_k(t) + f(1)t/2)`, each set to 0 when the diameter reaches `ℓ_0`, is a supermartingale. So all `m` diameters are still less than `ℓ_0` at `t_0` with probability at most `exp(m(ℓ_0^d - f(1)t_0/2)) = e^{-mℓ_0^d}`. We sum over the cells and get at most `(ℓ_0^d e^{-ℓ_0^d})^m ≤ ℓ_0^{-cm}`.

## 2. One phase

Write `ℓ = ℓ_i`, `ℓ' = ℓ^2`, `H = H_i`, `y = y_i`. A region is *middle* if `ℓ ≤ diam < ℓ'` and *large* if `diam ≥ ℓ'`. Let `b` be a cube of level `i+1`, and `3b`, `5b` the cubes with the same centre and 3 and 5 times the side.

**The good event `G_b`** (known at time `t_i`): among the cubes of level `i` that meet `5b` there are no three pairwise separated bad ones. On `G_b` these bad cubes lie in at most two cubes of side `19ℓ`. If the two have distance less than `4H`, we take one cube that contains both. So there is a set `V`, empty or one cube or two cubes at distance at least `4H`, with sides at most `5H`, such that `U_i ∩ 5b ⊂ V`.

On `5b` put `φ = φ_1 φ_2` with

`φ_1(z) = exp(-20d log ℓ · dist(z,3b)/ℓ')`, `φ_2(z) = min(1, exp((dist(z,V) - H)/ℓ))`,

and `φ = 0` outside `5b`. Let `ε_0 = e^4 ℓ^{-20d}`. For large `ℓ`:

(2) inside `5b`, `φ` changes at most by the factor `e^{2a/ℓ}` over a distance `a`;

(3) if `φ(z) > ε_0`, then `dist(z,V) ≥ 4ℓ`, and `z` has distance at least `20H` from the outside of `5b`.

For `t_i ≤ t ≤ t_{i+1}` let `ψ(A) = max{φ(z) : z ∈ A \ D_i}` (0 if there is no such `z`), and let `Q_b(t) = 1_{G_b} Σ ψ(A)` over the middle regions at time `t`.

**`Q_b` never increases.** Dust at time `t` is contained in `D_i`. So if two dust regions merge, the result has `ψ = 0`. If dust joins a middle region `A`, then `ψ(A)` stays, or the result is large and `ψ(A)` is lost. If two middle regions merge, the larger value stays or both are lost.

**Lemma 1.** Let `A` be a middle region at time `t` with `ψ(A) > eε_0`. Then there are regions `B ≠ A`, each of them large or middle with `ψ(B) ≥ e^{-2}ψ(A)`, which together have at least `x_i` common sides with `A`.

*Proof.* *A good place on the outer border.* Let `z ∈ A \ D_i` with `φ(z) = ψ(A)`. We walk from `z`, one cell at a time. If `dist(z,V) < H`, then this comes from one cube of `V`. We first walk straight away from it until the distance is `H`; `φ_2` does not fall. Now `φ_2 = 1`. Next we walk parallel to the first axis, in a direction in which the distance to `3b` does not grow for at least `1.5ℓ'` steps. When we meet the set of cells at distance less than `H` from a cube of `V`, which is itself a cube of side at most `7H`, we walk around it, moving sideways in the direction of the second axis, and return to our line. On the whole walk `φ_2` never falls, and `dist(·,3b)` grows by at most `15H`. So `φ ≥ φ(z)exp(-300dH log ℓ/ℓ') ≥ e^{-1}φ(z)`. The walk ends at distance more than `ℓ'` from `z`. Let `Â` be `A` together with all components of its complement except the unbounded one (on a torus: except the one that contains the outside of a cube of side `ℓ'` around `A`). `Â` has the diameter of `A`, so the walk leaves `Â`. Let `z'` be the last cell before it leaves `Â` for the first time, and `o_0` the next cell. Then `z' ∈ A`, because the other components of the complement have no common side with the unbounded one. So `φ(z') ≥ e^{-1}ψ(A) > ε_0`.

*The border near `z'`.* Let `O` be the set of cells outside `Â` that have a common side with `Â`. Each such side leads to a cell of `A`, for the same reason. `Â` has diameter at least `ℓ`, so it contains a cell at distance at least `(ℓ-1)/2` from `z'`. If we go from there straight away from `z'`, we leave `Â` through a cell of `O` at distance at least `ℓ/4` from `z'`. By (B) there is a path `o_0, o_1, …, o_p` of different cells of `O` in which consecutive cells are *-neighbours and only `o_p` has distance at least `ℓ/4` from `z'`. Suppose that fewer than `x_i` of the `o_k` are not dust at time `t`. Then the others form at most `x_i + 1` runs, and for large `ℓ` one run has diameter at least `ℓ/(10x_i) = 4y`. It is a *-connected set in `D_i(t) ⊂ D_i`, so it lies in `U_i ∩ 5b ⊂ V`. But it is within `ℓ/4 + 1` of `z'`, and `dist(z',V) ≥ 4ℓ`. This is a contradiction. So at least `x_i` of the cells `o_k` belong to regions `B ≠ A` that are not dust, and each of them has a common side with `A`.

*The value of `B`.* Let `B` be such a region, not large, and `o ∈ B` one of the cells above. The part of `B` that is connected to `o` within distance `ℓ/5` of `o` has diameter at least `ℓ/5 ≥ y`. If it were contained in `D_i`, it would lie in `V`, which is again impossible. So `B` has a cell outside `D_i` within `ℓ/2` of `z'`, and by (2) `ψ(B) ≥ e^{-1}φ(z') ≥ e^{-2}ψ(A)`. ∎

**Decay.** By (1), a region `A` as in Lemma 1 merges with these `B` at total rate at least `g(x_i)`, and each time `Q_b` loses at least `e^{-2}ψ(A)`. A merger is counted for at most two regions `A`. At most `5^dℓ^{2d}` regions have `ψ > 0`. So with `κ = g(x_i)/15` and `ε = 5^dℓ^{2d}eε_0` the drift of `Q_b` is at most `-κ(Q_b - ε)`.

**Several cubes.** Let `b_1, …, b_m` be separated cubes of level `i+1`. The cubes `5b_k` have distances at least `5ℓ'`. A merger that changes `Q_{b_k}` involves a middle region that meets `5b_k`. It cannot change two of the `Q_{b_k}`, since two adjacent middle regions together have diameter less than `2ℓ' + 1`. So with `t* = t_{i+1}` the product over `k` of the nonnegative processes `e^{-κ(t*-t)}Q_{b_k}(t) + ε(1 - e^{-κ(t*-t)})` is a supermartingale. Since `κ(t_{i+1} - t_i) = 20d log ℓ` and `Q_b(t_i) ≤ 5^dℓ^{2d}`,

(4) `E[Π_k Q_{b_k}(t_{i+1}) | past up to t_i] ≤ (5^dℓ^{2d}ℓ^{-20d} + ε)^m ≤ ℓ^{-17dm}`.

**Bad luck.** Let `F_b` be the event that `G_b` holds and that at time `t_{i+1}` some middle region contains a cell `z ∈ 3b` with `dist(z,V) ≥ 2H`. As at the end of the proof of Lemma 1, this region has a cell outside `D_i` within `ℓ/5` of `z`, so `Q_b(t_{i+1}) ≥ e^{-1}`. By (4) and Markov's inequality for the product

(5) `P(F_{b_1} ∩ … ∩ F_{b_m} | past up to t_i) ≤ (eℓ^{-17d})^m ≤ (ℓ^{-2c}/2)^m`.

## 3. The induction and the end of the proof of (a)

**Lemma 2.** If a cube `b` of level `i+1` is bad, then `G_b` fails or `F_b` happens.

*Proof.* Suppose that `b` is bad, `G_b` holds and `F_b` does not happen. There is a *-connected set `S ⊂ D_{i+1}` that meets `b` and has diameter at least `ℓ^{3/2}`. A *-connected part `S'` of `S` in `3b` still has diameter at least `ℓ^{3/2}`, because `ℓ^{3/2} ≤ ℓ'`. At time `t_{i+1}` each cell of `S'` lies in a region of diameter less than `ℓ`, so in `D_i`, or in a middle region, so within `2H` of `V`. The cells within `2H` of `V` lie in at most two cubes of side `9H`. In one coordinate the projection of `S'` is an interval of length at least `ℓ^{3/2}`. The two cubes cover at most `18H` of it, and what is left contains an interval `J` of length at least `(ℓ^{3/2} - 18H)/3 ≥ y`. A *-path in `S'` from one end of `J` to the other contains a *-connected piece that stays over `J` and projects onto `J`. It avoids the two cubes, so it lies in `D_i`. It has diameter at least `y`, so it lies in `U_i ∩ 5b ⊂ V`. This is a contradiction. ∎

Let `b_1, …, b_m` be separated cubes of level `i+1`, all bad. Then for some set `S` of indices `G_{b_k}` fails for `k ∈ S` and `F_{b_k}` happens for `k ∉ S`. If `G_{b_k}` fails for all `k ∈ S`, there are `3|S|` pairwise separated bad cubes of level `i`, three for each `k`, each chosen among `(5ℓ)^d`. By (B_i) and (5)

`P(all bad) ≤ Σ_S (5^{3d}ℓ^{3d-3c})^{|S|}(ℓ^{-2c}/2)^{m-|S|} ≤ ℓ^{-2cm} = ℓ_{i+1}^{-cm}`,

as `3d - 3c = -2c - 1` and so `5^{3d}ℓ^{3d-3c} ≤ ℓ^{-2c}/2` for large `ℓ`. This is (B_{i+1}).

*End.* Let `q_i = P(0 ∈ D_i, t_i < ζ)`. Then `q_0 ≤ ℓ_0^{-c}`. Let `0 ∈ D_{i+1}` but `0 ∉ D_i`. Then the region of 0 is middle at time `t_{i+1}`. Let `b` be the cube of level `i+1` that contains 0. Then `G_b` fails, or `F_b` happens, or `dist(0,V) < 2H`. In the last case there is a bad cube of level `i` within `7H` of 0. There are at most `(300d log ℓ_i)^d` cubes of level `i` so close. So `q_{i+1} - q_i ≤ ℓ_i^{-2c} + (300d log ℓ_i)^dℓ_i^{-c} ≤ ℓ_i^{-c+1}` and `q_i ≤ 2ℓ_0^{-c+1}` for all `i`. If `ζ > T`, then the region of 0 is finite at time `T`, so `0 ∈ D_i` for all large `i`. So `P(ζ > T) ≤ 2ℓ_0^{-c+1}`. The time `T` depends on `ℓ_0`. With `ℓ_0 → ∞` we get `P(ζ = ∞) = 0`. ∎

# Part B: a rule without percolation if I(f) = ∞

**Idea.** The rule wants the regions at time `t_j` to be the cubes of side `C^j` of a grid, roughly. In the next phase, regions that should become one cube of side `C^{j+1}` merge fast. Meanwhile neighbours that do not belong together merge at the rate `f(L)`, which we cannot forbid. The phase is so short that such a mistake is rare. A single mistake is repaired in the next phase, when everything near it becomes part of a larger cube. Only two mistakes close to each other do harm, and this is so rare that the density of mistakes does not grow. A phase may last for a constant times `1/f(C^{dj})`, and the sum of these times is infinite.

## 4. Constants, scales, good cubes

The constants are chosen in this order: `C`, a large power of 3 that depends on `d`; `R = (31C)^d` and `N = 3^dR`; a small `x`; a small `θ`; a large `K`. Section 9 says how small `x`, `θ` and how large `K` must be. `C` is so large that `C ≥ 100s`, where `s = 81(N_0 + 2)` and `N_0 = 1000d·21^d`.

Let `M_j = C^j`. Take nested grids of cubes of side `M_j`, `j ≥ 0`; cubes of the grid of side `M_j` have *level* `j`. For cubes `b, b'` of the same level `|b - b'|` is their index distance (in the maximum norm). For odd `k` let `kb` be the union of the cubes `b'` with `|b - b'| ≤ (k-1)/2`. The *core* `b°` is the middle third of `b`, and `b° = b` for level 0. Let

`F_j = f(2d(2M_{j+1})^d)`, `τ_j = θ/F_j`, `t_0 = 0`, `t_{j+1} = t_j + τ_j`.

With `a_j = 2d(2M_{j+1})^d` we have `∫_{a_j}^{a_{j+1}} dx/(x f(x)) ≤ (d log C)/f(a_j)`. So `I(f) = ∞` gives `t_j → ∞`.

At time `t_j` a cube `b` of level `j` is *good* if `b°` lies in one region, and if each region that meets `b` has diameter at most `3M_j` and contains the core of a cube `b'` with `|b - b'| ≤ 1`. So at most `3^d` regions meet a good cube. Let `X_j(b) = 0` if `b` is good; if `b` is *bad*, let `X_j(b) ≥ 1` be the number of regions that meet `b`. We shall prove

**(H_j)** for all `m` and all cubes `b_1, …, b_m` of level `j` with pairwise index distances at least 40: `E Π_k X_j(b_k) ≤ x^m`.

At time 0 all cubes of level 0 are good, so (H_0) holds.

## 5. The rule in phase j

Everything in this section is fixed at time `t_j`. A region is *visible* if it meets a good cube of level `j`, and *hidden* otherwise. So visible regions have diameter at most `3M_j`. A *node* is a visible region, or a connected component of the union of all hidden regions. So two adjacent hidden regions lie in the same node. For a cube `B` of level `j+1` let `Z_B` be the set of cells of `B` at distance at least `100M_j` from the outside of `B`.

*Labels.* A label is a cube of level `j+1`. A node that meets `Z_B` for exactly one `B` gets the label `B`. If a node meets no `Z_B`, look at the shortest chains of adjacent nodes from it to a node that has got a label in this way. If there are any, the node takes the label of the next node on such a chain, by some fixed rule for the choice. All other nodes get no label. The regions in a node have its label.

*During the phase* let `λ(A)` be the set of the labels of all regions of time `t_j` contained in `A`. Two adjacent regions `A, A'` are a *fast pair* if `λ(A)` and `λ(A')` have a common element and any two elements of `λ(A) ∪ λ(A')` have index distance at most 3. The rule for `t_j ≤ t < t_{j+1}` is

`r(A,A') = max(f(L(A,A')), KF_j)` for fast pairs, `r(A,A') = f(L(A,A'))` for all other adjacent pairs.

If `f = 1`, then `1 ≤ r ≤ K`. We call a merger of `A` and `A'` *wrong* if `λ(A) ∩ λ(A') = ∅`.

## 6. Calm cubes

A cube `B` of level `j+1` is *calm* if any two bad cubes of level `j` in `31B` have index distance less than 80. Then all bad cubes in `31B` lie in a cube `W` that consists of `80^d` cubes of level `j`. Let `B` be calm, and

`n_B = N + Σ X_j(b)`, the sum over the bad cubes `b ⊂ 31B` of level `j`.

**Lemma 3.** (i) A hidden node that meets `29B` is contained in `W`. (ii) Each node that meets `27B` has a label, and the label has distance at most `sM_j` from each cell of the node. (iii) For `|B' - B| ≤ 10` the union `U_{B'}` of the nodes with label `B'` is connected, contains `Z_{B'}` and so the core of `B'`, and lies within `sM_j` of `B'`. So `diam U_{B'} ≤ 2M_{j+1}`. (iv) If two nodes that meet `27B` are adjacent, their labels have index distance at most 1.

*Proof.* (i) A hidden node is connected and meets only bad cubes. As long as it stays in `31B`, it stays in `W`, whose side `80M_j` is less than `M_{j+1}`. So it cannot leave `31B`.

(ii) By (i) all nodes that meet `29B` have diameter at most `80M_j`, so they meet at most one of the sets `Z_{B'}`. Consider first a visible node that meets `27B` or is adjacent to such a node, and that meets no `Z`. It meets a good cube `b` of level `j`; let `B'` be the cube of level `j+1` that contains `b`. *There is a path of at most `400d` steps from `b` to a cube in `Z_{B'}`. It runs through cubes of level `j` in `B'`, each having a face in common with the next, and only its first 80 steps can lead through bad cubes.* If `b` lies in `W`, we first go parallel to the first axis, in a direction in which `B'` continues for at least 80 more cubes, until we have left the range of `W`. This takes at most 80 steps, and here the cubes may be bad. Now one coordinate lies outside the range of `W`; if `b` does not lie in `W`, this is so from the start. We keep this coordinate and change the others one after the other, each by at most 200 steps, until each of them is outside the range of `W` and at depth more than 100 in `B'`, counted in cubes. Then we change the coordinate that we had kept in the same way, now also through the range of `W`. All cubes of this part of the path lie outside `W`, so they are good. In all there are at most `80 + 200d ≤ 400d` steps.

*The chain along this path.* The cubes of the path form a connected set that is covered by nodes. So among the nodes that meet the path there is a chain from our node to a node that meets `Z_{B'}`. A visible node that meets the path has diameter at most `3M_j` and meets a good cube. This good cube has index distance at most 3 from a cube of the path, and at most `3^d` regions meet it. So at most `(400d + 1)·7^d·3^d` visible nodes meet the path. Two different hidden nodes are never adjacent, so there are no two hidden nodes in a row in a chain. So the shortest chain from our node to a node that meets some `Z` has at most `2(400d + 1)·21^d ≤ N_0` steps. A hidden node that meets no `Z` is adjacent only to visible nodes, so for it there are at most `N_0 + 1` steps. All nodes of the chain have diameter at most `80M_j`, so the chain stays within a distance of `sM_j`, and in `29B`. It ends in a node that meets `Z_{B''}`, where `B''` is the label.

(iii) All nodes that meet `Z_{B'}` have the label `B'`, and `Z_{B'}` is connected. Each other node with label `B'` is joined to one of them by a chain of nodes with this label. If one of the nodes in such a chain had a cell at distance more than `sM_j` from `B'`, then the first such node, seen from `Z_{B'}`, would meet `27B`, against (ii).

(iv) By (ii) two such labels have distance at most `2sM_j + 1 < M_{j+1}`. ∎

**Counting.** At time `t_j` at most `N` visible regions, and at most `n_B` regions in all, meet `29B`, since every visible region that meets `29B` meets a good cube in `31B`. If two adjacent regions have different labels, at least one of them is visible. So

(6) there are at most `N n_B` pairs of adjacent regions with different labels of which one label is at index distance at most 10 from `B`.

Call a label `B'` with `|B' - B| ≤ 10` *clean* if no region with label `B'` is hidden or adjacent to a hidden region. Then

(7) at most `N^2` of the pairs in (6) contain a region with a clean label, and any two labels that are not clean have index distance at most 1.

The second statement holds because then `U_{B'}` comes within distance 1 of `W`, so `B'` has distance at most `sM_j + 1` from `W`, and `80M_j + 2sM_j + 2 < M_{j+1}`.

## 7. One phase near a calm cube

Let `B` be calm. For a label `B'` let `ν_{B'}(t)` be the number of regions `A` at time `t` with `B' ∈ λ(A)`. It never increases, and a wrong merger does not change it. Let

* `S_B(t) = Σ (ν_{B'}(t) - 1)` over `|B' - B| ≤ 1`,
* `E_1`: the event that a region with a clean label `B'`, `|B' - B| ≤ 10`, has taken part in a wrong merger,
* `E_2`: the event that a region with a label `B'`, `|B' - B| ≤ 1`, has taken part in a wrong merger.

**(8)** `X_{j+1}(B) ≤ n_B 1_{E_1} + 3^d 1_{E_2} + (3^d + 1) S_B 1_{not E_1}`, everything at time `t_{j+1}`.

For at most `n_B` regions meet `B` at time `t_j`, and their number does not grow. This settles the case `E_1`. Each region that meets `B` has a label at index distance at most 1 from `B`. So there are at most `3^d + S_B` of them. This settles the cases `E_2` and `S_B ≥ 1`. If neither `E_1` nor `E_2` has happened and `S_B = 0`, then for `|B' - B| ≤ 1` the only region with label `B'` is `U_{B'}`. By Lemma 3 the cube `B` is then good.

**(9)** *As long as `E_1` has not happened, it happens at rate at most `N^2F_j`. As long as `E_2` has not happened, it happens at rate at most `N n_B F_j`.*

If a region has a label `B'` and also other labels, then a region with label `B'` has taken part in a wrong merger. So before `E_1` a region `A` with a clean label `B'` has no other label. So it lies in `U_{B'}`, `|A| ≤ (2M_{j+1})^d`, and it merges with a neighbour without the label `B'` at rate `f(L) ≤ f(2d|A|) ≤ F_j`. Each such pair of regions contains a pair of (7), and different pairs contain different ones. The argument for `E_2` is the same, with (6).

**(10)** *As long as `E_1` has not happened, and if `|B' - B| ≤ 1` and `ν_{B'} ≥ 2`, there are at least `ν_{B'}/2` fast pairs of regions with label `B'`.*

Let `B' ∈ λ(A)`. We claim that all elements of `λ(A)` have index distance at most 1 from `B'`. Suppose that `λ(A)` has another element. Then no element of `λ(A)` is clean. If all elements have index distance at most 10 from `B`, the claim follows from (7). Otherwise, since `A` is connected, Lemma 3 (iv) shows that `λ(A)` has elements at index distance 3 and 6 from `B`. Neither is clean, and their distance is at least 3, against (7). Now `U_{B'}` is connected and covered by the regions with label `B'`. So if there are at least two, each has a neighbour among them. By the claim all these pairs are fast.

So the fast pairs in (10) lower `S_B` at rate at least `(K F_j/2) S_B`. All labels in such a pair have index distance at most 2 from `B`.

## 8. Several cubes

Let `B_1, …, B_m` be cubes of level `j+1` with pairwise index distances at least 40. First let all be calm. We write `n_k, E_1^k, E_2^k, S_k` for the quantities of `B_k`. With `ρ = t_{j+1} - t` let

`u_k(t) = n_k (1_{E_1^k} + N^2F_jρ 1_{not E_1^k}) + 3^d (1_{E_2^k} + N n_kF_jρ 1_{not E_2^k}) + (3^d + 1) e^{-KF_jρ/2} S_k 1_{not E_1^k}`.

**Lemma 4.** `Π_k u_k` is a supermartingale in the phase.

*Proof.* We look at the mergers that change some `u_k`.

* *`E_1^k` or `E_2^k` happens.* The merger is wrong, so it changes no `ν`. One of the two regions has only one label, at index distance at most 10 from `B_k`, and lies in its `U`. If one of the events happened for `B_l`, `l ≠ k`, at the same moment, then the other region would have only one label, at index distance at most 10 from `B_l`. But the two regions are adjacent, so their labels have index distance at most 1, against `40 - 20 > 1`. So only `u_k` changes.
* *A fast pair of (10) for `B_k` merges.* All its labels are close to `B_k`, so of all `S_l` only `S_k` changes. The pair has a common label, so the merger is not wrong.
* *All other mergers* can only lower the `S_l`, so they do not raise the product.

By (9) and (10) the first two kinds of mergers, together with the change of `ρ`, give each `u_k` a drift that is not positive, while the other factors stay. ∎

By (8) `X_{j+1}(B_k) ≤ u_k(t_{j+1})`. At time `t_j` each region has at most one label, so `S_k(t_j) ≤ n_k`. Also `n_k ≤ N(1 + Σ_b X_j(b))`. So

`E[Π_k X_{j+1}(B_k) | past up to t_j] ≤ Π_k u_k(t_j) ≤ Π_k ε (1 + Σ_{b ⊂ 31B_k} X_j(b))` with `ε = N(N^2θ + 3^dNθ + (3^d + 1)e^{-Kθ/2})`.

If `B` is not calm, there are bad cubes `b', b''` of level `j` in `31B` with index distance at least 80. Each bad cube in `31B` has index distance at least 40 from one of them. So `Σ_b X_j(b) ≤ Σ* X_j(b)X_j(b')`, where `Σ*` runs over the ordered pairs of cubes of level `j` in `31B` with index distance at least 40, and `Σ* ≥ 1`. At most `N + Σ_b X_j(b)` regions meet `B`, so `X_{j+1}(B) ≤ 2N Σ* X_j(b)X_j(b')`. This is known at time `t_j`. So in all cases, for any calm and not calm `B_1, …, B_m`,

(11) `E[Π_k X_{j+1}(B_k) | past up to t_j] ≤ Π_k ( 2N Σ*_{b,b' ⊂ 31B_k} X_j(b)X_j(b') + ε(1 + Σ_{b ⊂ 31B_k} X_j(b)) )`.

## 9. The induction

Suppose (H_j). We take the mean of (11) and multiply out. The sets `31B_k` have distances at least `9M_{j+1}` from each other, so all cubes of level `j` in one product have pairwise index distances at least 40. By (H_j)

`E Π_k X_{j+1}(B_k) ≤ (2N R^2 x^2 + ε(1 + Rx))^m ≤ x^m`,

if `x ≤ 1/(4NR^2)` and `ε ≤ x/4`. This is (H_{j+1}). We also want `x ≤ (2·3^d)^{-2·79^d}`. Such an `x` depends only on `d`. Then we choose `θ` so small and after that `K` so large that `ε ≤ x/4`.

## 10. End of the proof of (b)

Let `ℓ ≥ 3`, and suppose that at time `t_j` the region of 0 has diameter more than `2ℓM_j`. Then it is hidden and meets only bad cubes. So there is a path of `ℓ` different bad cubes of level `j` that starts at the cube of 0, in which consecutive cubes have index distance 1. There are at most `3^{dℓ}` such paths. Each contains at least `ℓ/79^d` cubes with pairwise index distances at least 40. So by (H_j)

(12) `P(the region of 0 has diameter more than 2ℓM_j at time t_j) ≤ 3^{dℓ} x^{ℓ/79^d} ≤ 2^{-ℓ}`.

Regions only grow, so the same bound holds at all times `t ≤ t_j`. Since `t_j → ∞`, this is the claim.

**Tori.** Let `T > 0` and `t_J ≥ T`. On each torus whose side is a multiple of `M_J` and at least `100M_J` the rule can be used up to time `t_J`, since only the grids of level at most `J` are needed. The bound (12) does not depend on the torus.

**The process on `Z^d`.** Shift the grids at random, so that the law is invariant under translations. Take tori of side `100M_J`, `J → ∞`. In a finite box there are at most as many mergers as cells, and by (12) the regions that meet the box are uniformly bounded in probability up to each time `t_j`. So a subsequence of the laws converges to the law of a process on `Z^d`. The rate of a pair is a function of the state at time `t_j` and of the present state in a finite neighbourhood, whose size is bounded in probability, too. Near a calm cube Lemma 3 finds the labels in a bounded distance. Elsewhere the label of a node depends on the shortest chains from it to a node that meets `Z_B` for exactly one `B`. Such a node exists near every calm cube. By (H_j) the probability that `m` given cubes of level `j+1` with pairwise index distances at least 40 are all not calm is at most `(R^2x^2)^m`, so the distance to the nearest calm cube is bounded in probability. Visible nodes have diameter at most `3M_j`, and hidden nodes are finite, since the proof of (12) only uses that they are connected and meet only bad cubes. So the shortest chain has a finite length, and only the finitely many nodes up to this length matter for the label. So the limit has the rates of the rule, and (12) holds for it. ∎

## 11. Where the hypotheses are used

* In Part A the lower bound for `r` is used at the start of the induction and under "Decay". Nothing is assumed about upper bounds.
* In Part B the rule may exceed `f(L)` on fast pairs. This is what makes it a rule: with `r = f(L)` for all pairs there are no fast pairs, and nothing repairs the mistakes. So Part B says nothing about `r = f(L)` itself.
* No correlation inequality is used.
