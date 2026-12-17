# Draft proof: empires percolate exactly when the integral of dx/(x f(x)) is finite

**Status: a written proof exists; nobody but its author has read it.** Claim: `research/empires-percolate-iff-the-osgood-integral-is-finite.md`.

## 0. Setting and theorem

Cells are the unit squares of the square lattice, in the plane or on a torus `(Z/nZ)^2`. Empires are sets of cells connected through common sides. `L(A,B)` is the number of common sides of `A` and `B`, and `|A|` is the number of cells. Distances are in the maximum norm; neighbouring cells have distance 1. `diam(A)` is the smallest `m` such that `A` lies in a square of `m × m` cells (infinite, or `n` on the torus, if there is none). So `|A| ≤ diam(A)^2` and `L(A,B) ≤ 4 min(|A|,|B|)`.

At time 0 every cell is an empire. Two adjacent empires `A`, `B`, at least one of them finite, merge at intensity `r(A,B)` given the past. Two mergers never happen at the same instant if both change empires that are contained in one bounded region. The rate `r` may depend on everything, also on the past. Let `f: [1,∞) → (0,∞)` be nondecreasing and

`I(f) = ∫_1^∞ dx / (x f(x))`.

**Theorem.**
* **(a)** If `I(f) = ∞` and `r(A,B) ≤ f(4 min(|A|,|B|))` for all adjacent `A, B`, then almost surely there is no infinite empire at any finite time. This covers all `r ≤ f(L(A,B))`.
* **(b)** If `I(f) < ∞` and `r(A,B) ≥ f(L(A,B))` for all adjacent `A, B`, then almost surely there is an infinite empire at some finite time.

So for `r = f(L)` and for `r = f(min(|A|,|B|))` there is percolation if and only if `I(f) < ∞`. (For the second rate use `f(max(1, x/4))` in (b); this does not change whether the integral is finite.)

On tori the proofs give bounds that do not depend on `n`: (a) `sup_n P(diam of the empire of 0 at time T ≥ M) → 0` as `M → ∞`, for every `T`; (b) for every `ε` there is `T` with `P(diam of the empire of 0 at time T ≥ M) ≥ 1 - ε` for every `M` and all `n ≥ n(M)`.

We do not construct the process in the plane; the theorem is about every process with the property above. `log` is the natural logarithm.

# Part A: no percolation if I(f) = ∞

## 1. The ghost process

This is the tool of `bounded-merger-rates-never-make-an-infinite-empire-proof`, with a different cost.

A **state** is a finite simple graph. Its vertices are *heads*, each with a set of cells. Some heads are *locked*, by a monotone rule: a head that contains a locked head is locked. A target set `b` of cells is fixed. Let `0 < s ≤ 1/24`. A policy looks at the state and stops, or picks a head `C` that is not locked and has `N ≤ 12` neighbours. With probability `s` for each neighbour `Z`, `C` is merged into `Z` (`Z` keeps its name, gets the cells of `C` and is joined to the neighbours of `C`; state `σ^Z`). With probability `1 - sN`, `C` is deleted (state `σ^†`). Let `Y` be the number of heads present at the end that meet `b`, and `V(σ,s) = min_π E^π_s[Y]`. This is a minimum of finitely many polynomials in `s`, and for each `s` one policy is optimal from all states.

**Lemma 1.** Let `σ ≼ σ'`: the heads of `σ` are among those of `σ'`, with fewer edges, smaller cell sets, fewer locks. Then `V(σ,s) ≤ V(σ',s)`.

*Proof.* Imitate an optimal policy for `σ'`. If it picks `C` and `C` is not in `σ`, do nothing. If `C` is in `σ`, pick it; if it goes to a common neighbour in `σ'`, do the same, otherwise delete it. The relation is kept. At the end each head present in `σ` is present in `σ'` with at least the same cells. ∎

**Lemma 2.** Let `σ/AB` be the state after merging `A` and `B`. For almost every `s`

`Σ (V(σ/AB,s) - V(σ,s))^+ ≤ ∂_s V(σ,s)`,

where the sum is over adjacent pairs that are not both locked. If both are locked, then `V(σ/AB,s) ≤ V(σ,s)`.

*Proof.* Let `π` be optimal at `s`. As `V(σ,·)` is a minimum of polynomials, at points where it is differentiable `∂_s V` is the derivative of the polynomial of `π`, and this is

(1) `E^π Σ_i Σ_{Z ~ C_i} (V(σ_i^Z) - V(σ_i^†))`,

where `C_i` is the head picked in step `i`. All terms are `≥ 0` by Lemma 1. For an adjacent pair let `τ` be the first step in which `A` or `B` is picked. Until then both are present and adjacent. Change the process at step `τ` only: the picked head goes to the other one of the two with probability 1. Imitate this from `σ/AB`: before `τ` pick the same heads; if the picked head is adjacent to both `A` and `B` and goes to `B`, delete it; at `τ` do nothing; afterwards go on as in Lemma 1. If `τ = ∞`, then at the end `A` and `B` are two heads in the first process and at most one, with at most their union as cells, in the second, so `Y` is not larger there. Hence `V(σ/AB)` is at most the mean of `Y` in the changed process, and

`V(σ/AB) - V(σ) ≤ E[1_{τ<∞}(V(σ_τ^{Z*}) - V(σ_τ))] ≤ E[1_{τ<∞}(V(σ_τ^{Z*}) - V(σ_τ^†))]`,

with `Z*` the other head. This is one of the terms in (1), and different pairs belong to different terms. If both heads are locked, `τ = ∞`. ∎

**Proposition 3.** Let `σ_t` be a random process of states with finitely many jumps, of two kinds: (i) two adjacent heads, not both locked, merge, each pair at intensity at most `F`; (ii) two locked heads merge. Then `V(σ_t, s - Ft)` is a supermartingale for `Ft < s`. If several such processes `σ^1, ..., σ^m` are driven by the same mergers, and a merger of kind (i) for one of them does not change the others, then `Π_k V_k(σ^k_t, s - Ft)` is a supermartingale.

*Proof.* Between jumps `V` changes at speed `-F ∂_s V`. By Lemma 2 the jumps of kind (i) give a drift of at most `F ∂_s V`, those of kind (ii) at most 0. In the product, a jump of kind (i) changes one factor only, and a jump of kind (ii) raises no factor. All factors are `≥ 0`, so the drifts add up to at most 0. ∎

## 2. How far ghosts reach

Let `M` be a power of 4 and `b` a square of side `M`. Let `Λ` be the square of side `5M` with the same centre, and `Λ'` the set of cells at distance at most 1 from `Λ`. On the torus let `n ≥ 100 M`. From a partition into empires we make a state: heads are the empires that meet `Λ'`; a head is *top* if it is not contained in `Λ`; edges are the adjacencies, without those between two top heads. For `ℓ ∈ {1, 4, 16, ..., M}` lock the heads that are top or have diameter `≥ ℓ`, and write `V_ℓ` for the value with target `b`. Put

`w_M(C) = min(1, diam(C)/M)^3`, `X(σ) = Σ w_M(C)` over all heads `C` of `σ`.

**Proposition 4.** There is a universal constant `A` such that for `s = 2^-15` and all states of this kind

`Σ_ℓ (ℓ/M)^3 V_ℓ(σ,s) ≤ A X(σ)`.

*Proof.* The policy: as long as there is an unlocked head with at most 12 neighbours, pick one. All sums over `ℓ` and `m` are over the powers of 4 from 1 to `M`. Let `h_y` be the number of heads of `σ` with diameter `≥ y`. Then

(2) `Σ_ℓ (ℓ/M)^3 h_ℓ ≤ (64/63) X`.

*Chains.* Heads keep their names; the empire that gave the name is the *root*, and the empires absorbed by a head are its *members*. To each edge `{Z,Z'}` we attach a chain of empires of `σ`, from the root of `Z` to the root of `Z'`, consecutive ones adjacent, all others being members of `Z` or `Z'`. Its length is the sum of `diam + 1` over the empires strictly between the ends; at the start all lengths are 0. When `C` is merged into `Z`, and `Z'` is another neighbour of `C` not yet adjacent to `Z`, the new edge gets the chain through the root of `C`, of length `len(ZC) + diam(C) + 1 + len(CZ')`, with `diam(C)` that of the root. In the same way every member `E` of a head `Z` has a chain from the root of `Z` inside `Z`, whose length now includes `E`. Let `ρ(Z)` be the largest of these lengths. When `C` is merged into `Z`, the new members get chains of length at most `λ = len(ZC) + diam(C) + 1 + ρ(C)`. Every cell of `Z` is within `ρ(Z)` of the root, so

(3) `diam(Z) ≤ diam(root of Z) + 2ρ(Z)`.

*Counting.* Let `N_m` be the mean number of new edges of length `≥ m`, `R_m` the mean number of mergers with `λ ≥ m`, and `u_m = N_m + R_m`. Each head is picked at most once, its root is an empire of `σ` contained in `Λ`, and it has at most 12 neighbours when it is picked. So

(4) `u_1 ≤ 12s h_1 + 132s h_1 ≤ 200 s h_1`.

Let `m ≥ 4`. If a sum of three terms is `≥ m`, then one term is `≥ m/3`. If `diam(C) + 1 ≥ m/3`, then `diam(C) ≥ m/4` (clear for `m = 4`, and `m/3 - 1 ≥ m/4` for `m ≥ 12`). An edge of length `≥ m/3` is not one of the first edges, and it is used at most once, when one of its ends is picked. The new edges that use it have mean number at most `22 s`: the picked head goes along this edge (probability `s`, at most 11 new edges), or it goes to one of at most 11 others and joins it to the far end. If `ρ(C) ≥ m/3` then an earlier merger into `C` had `λ ≥ m/3`. Hence `N_m ≤ 132 s h_{m/4} + 22 s N_{m/4}`, `R_m ≤ 12 s h_{m/4} + 12 s R_{m/4} + s N_{m/4}` and

(5) `u_m ≤ 200 s (u_{m/4} + h_{m/4})`.

Let `U = Σ_m (m/M)^3 u_m`. By (4), (5) and (2), `U ≤ 64 · 200 s (U + (64/63)X) + 200 s (64/63) X`. As `12800 s < 0.4`, this gives `U ≤ 2X`. These bounds do not depend on `ℓ`.

*Heads at the end.* By (3) a head `Z` with `diam ≥ ℓ ≥ 4` at the end has a root of diameter `≥ ℓ/2` or `ρ(Z) ≥ ℓ/4`. So

(6) `E #{Z at the end: diam(Z) ≥ ℓ} ≤ h_{ℓ/4} + u_{ℓ/4}` for `ℓ ≥ 4`, and `≤ h_1` for `ℓ = 1`.

Also `w_M(Z) ≤ 4 w_M(root) + 32 min(1, ρ(Z)/M)^3`, and `min(1, ρ/M)^3 ≤ 64 Σ_{m ≤ ρ} (m/M)^3`. Hence

(7) `E Σ_{Z at the end} w_M(Z) ≤ 4X + 2048 U ≤ 4100 X`.

*Heads that got stuck.* At the end each head is top, or has `diam ≥ ℓ`, or has at least 13 neighbours. Let `G` be the graph at the end. It is planar (toroidal on the torus), since it comes from the graph of adjacent empires by contracting edges and deleting. So every subgraph with `v` vertices has at most `3v` edges. For every function `φ ≥ 0` on the vertices of a finite subgraph this gives, by integrating over the level sets of `φ`,

(8) `Σ_{edges ZZ'} min(φ(Z), φ(Z')) ≤ 3 Σ_Z φ(Z)`.

Let `D_0` be the set of heads that meet `b`. A head in `D_i` is *fat* if `diam ≥ M/(1+i)^2`, and *open* if it is not fat, not top and has `diam < ℓ`. Let `D_{i+1}` be the set of heads outside `D_0 ∪ ... ∪ D_i` that are adjacent to an open head of `D_i`.

A top head in some `D_i` is fat. Otherwise there is a chain `Z_0, ..., Z_i` of adjacent heads with `Z_k ∈ D_k`, none of them fat, from `b` to a cell outside `Λ`. This cell has distance more than `2M` from `b`, but the distance is at most `Σ_k diam(Z_k) < M Σ_k (1+k)^-2 < 1.65 M`.

Put `φ = 0.7^i` on `D_i`. An open head `Z ∈ D_i` has at least 13 neighbours, all in `D_0 ∪ ... ∪ D_{i+1}`, so with `φ ≥ 0.7 φ(Z)`. By (8), `9.1 Σ_open φ ≤ 6 Σ_all φ`, so `Σ_open φ ≤ 2 Σ_{not open} φ`. A head that is not open is fat or has `diam ≥ ℓ`. For a fat head in `D_i`, `w_M ≥ (1+i)^-6`, so `φ ≤ 10^5 w_M`. Therefore

(9) `|D_0| ≤ 3 · 10^5 Σ_Z w_M(Z) + 3 #{Z : diam(Z) ≥ ℓ}`.

*Sum.* `V_ℓ ≤ E|D_0|`. Multiply (9) by `(ℓ/M)^3`, take means and sum over `ℓ`, with (7) for the first part and (6), (2) and `U ≤ 2X` for the second. ∎

## 3. One step in time

For a square `b` of side `M` let `X^M_b(t) = Σ w_M(C)` over the empires `C` at time `t` that meet `b`, and in the same way `X^M_{Λ'}(t)`. Squares of side `M` are *separated* if any two have distance at least `9M`.

**Proposition 5.** Let `b_1, ..., b_m` be separated squares of side `M`, and `t' ≥ t` with `f(4M^2)(t' - t) ≤ s/2`, `s = 2^-15`. Then

`E[Π_k X^M_{b_k}(t') | past up to t] ≤ Π_k (64 A X^M_{Λ'_k}(t))`.

*Proof.* Choose `ℓ_k` for each `k` and let `σ^k` be the state of section 2 for `b_k` with locks at `ℓ_k`. If two heads of `σ^k`, not both locked, are adjacent, then one of them, `A`, lies in `Λ_k` and has diameter `< ℓ_k ≤ M`. So `|A| ≤ M^2`, and the rate is at most `F = f(4M^2)`. All neighbours of `A` are visible in `σ^k`. A merger of `A` with `B` does not change the other states: `A` does not come near `Λ'_j`, and if `B` meets `Λ'_j`, it is top there before and after. All other changes of `σ^k` are mergers of locked heads (top heads may also merge outside `Λ'_k`). So Proposition 3 applies. An empire of diameter `≥ ℓ_k` that meets `b_k` is locked, so it is never picked. So the number `n_ℓ(b_k)` of these empires at time `t'`, for `ℓ = ℓ_k`, is at most `V_ℓ(σ^k_{t'}, s')` for every `s' > 0`. We use this for `s' = s - F(t' - t) ≥ s/2`. Hence `E[Π_k n_{ℓ_k}(b_k) | past] ≤ Π_k V_{ℓ_k}(σ^k_t, s)`. Finally `w_M(C) ≤ 64 Σ_{ℓ ≤ diam C} (ℓ/M)^3`, so `X^M_b ≤ 64 Σ_ℓ (ℓ/M)^3 n_ℓ(b)`. Expand the product, use the bound for each choice of `(ℓ_k)`, sum, and apply Proposition 4. ∎

## 4. From one scale to the next

**H(M,x,t):** for every `m` and all separated squares `b_1, ..., b_m` of side `M`, `E Π_k X^M_{b_k}(t) ≤ x^m`.

**Proposition 6.** There is a power `K` of 4 with the following property. Let `x ≤ 10^-4`, let `H(M,x,t)` hold, and let `t' = t + s/(2f(4K^2M^2))`. Then `H(KM,x,t')` holds.

*Proof.* Let `b` have side `KM`, with `Λ'` as before. Cover `Λ'` by a grid of squares `c` of side `M`; at most `36K^2` of them meet `Λ'`. Let `C` be an empire that meets `Λ'`.

If `diam(C) < M`, then `w_{KM}(C) = K^-3 w_M(C)`.

If `diam(C) ≥ M`, let `4^i` be the largest power of 4 with `4^i ≤ K` and `4^i M ≤ diam(C)`. Then `w_{KM}(C) ≤ (4^{i+1}/K)^3`. Let `c` be a grid square that meets `Λ'` and `C`. The grid squares that meet `C` form a connected set of at least `4^i` squares. Take a maximal subset that contains `c` and in which any two squares have index distance at least 10; then they are separated. It has at least `4^i/361` elements, and it is connected for the relation "index distance at most 19". So it contains a set `S ∋ c`, connected for this relation, with exactly `n_i = ⌈4^i/361⌉` elements. There are at most `5000^{n_i}` such sets `S` for given `c`. All squares `c' ∈ S` have `X^M_{c'} ≥ w_M(C) = 1`. So the number of empires of this kind that meet `c` is at most `Σ_S Π_{c' ∈ S} X^M_{c'}`. Together

`X^{KM}_{Λ'} ≤ K^-3 Σ_c [ X^M_c + Σ_{i: 4^i ≤ K} 4^{3i+3} Σ_{S ∋ c, |S| = n_i} Π_{c' ∈ S} X^M_{c'} ]`.

The squares of `S` are within `KM` of `Λ'`. So if `b_1, ..., b_m` are separated squares of side `KM`, then all squares used for different `k` have distance at least `9KM - 2(3KM + 1) ≥ 9M`. Multiply out and use `H(M,x,t)`:

`E Π_k X^{KM}_{Λ'_k}(t) ≤ (36 K^-1 [x + Σ_i 4^{3i+3} (5000x)^{n_i}])^m ≤ (A_3 K^-1 x)^m`,

where `A_3` is universal, because `5000 x ≤ 1/2`. By Proposition 5 at scale `KM`, `E Π_k X^{KM}_{b_k}(t') ≤ (64 A A_3 K^-1 x)^m`. Choose `K ≥ 64 A A_3`. ∎

## 5. End of the proof of (a)

Let `0 < x ≤ 10^-4` and let `M_0 ≥ 1/x` be a power of 4. At time 0 all empires are cells, so `X^{M_0}_b(0) = M_0^2 · M_0^-3 ≤ x`, and `H(M_0,x,0)` holds. Put `M_j = K^j M_0`, `t_0 = 0`, `t_{j+1} = t_j + s/(2f(4M_{j+1}^2))`. By Proposition 6, `H(M_j,x,t_j)` holds for all `j`. As `f` is nondecreasing,

`∫_{4M_j^2}^{4M_{j+1}^2} dx/(x f(x)) ≤ 2 log K / f(4M_j^2)`,

so `I(f) = ∞` gives `t_j → ∞`. Let `T < ∞`. For all large `j` we have `t_j ≥ T`, and a square of side `M_j` meets an empire of diameter `≥ M_j` at time `T` with probability at most `E X^{M_j}_b(t_j) ≤ x`. Take squares of side `M_j` centred at the origin and let `j → ∞`: the probability that there is an infinite empire at time `T` is at most `x`. Here `x` can be as small as we like. ∎

*Rate.* Up to constants the scale `M(t)` in this proof is given by `∫_1^{M(t)} dx/(x f(x)) = t`. For bounded rates this says that empires have grown at most exponentially.

# Part B: percolation if I(f) < ∞

## 6. Scales

If `L_1, L_2, ... ≥ 1` are integers with sum `≥ x`, then

(10) `Σ f(L_i) ≥ g(x) := min(f(√x), f(1) √x)`,

since one `L_i` is `≥ √x` or there are more than `√x` of them. `g` is nondecreasing and `I(g) ≤ 2 I(f) + 2/f(1) < ∞`.

Let `ℓ_0 = 16^q` be large, `ℓ_{i+1} = ℓ_i^2`. "Large" below means that `ℓ_0` exceeds a universal constant. Put `y_i = ℓ_i^{3/4}`, `x_i = ℓ_i^{1/4}/40`, `H_i = ⌈40 ℓ_i log ℓ_i⌉`. Let `t_0 = 4ℓ_0^2/f(1)` and `t_{i+1} = t_i + 600 log ℓ_i / g(x_i)`. Since `log x_i - log x_{i-1} = (1/8) log ℓ_i`, we have `log ℓ_i/g(x_i) ≤ 8 ∫_{x_{i-1}}^{x_i} dx/(x g(x))` for `i ≥ 1`, so `T = lim t_i < ∞`.

Let `ζ` be the first time with an infinite empire. We only have to look at the process before `ζ`: below, all events and all quantities at a time `t` are understood as empty or 0 if `ζ ≤ t`.

The *dust* `D_i(t)` is the set of cells whose empire has diameter `< ℓ_i` at time `t`. It can only shrink. Let `D_i = D_i(t_i)`. Two cells at distance 1 are *-neighbours. Let `U_i` be the union of the *-connected subsets of `D_i` with diameter `≥ y_i`. Cover the plane by nested grids of squares of side `ℓ_i`. A square of level `i` is *bad* if it meets `U_i`. Squares of level `i` are separated if their index distance is at least 10. We prove by induction

**(B_i)** for all `m` and all separated squares of level `i`: `P(all m are bad) ≤ ℓ_i^{-7m}`.

*Start.* A bad square of level 0 contains a cell whose empire has diameter `< ℓ_0` at time `t_0`. Fix cells `z_1, ..., z_m` in the squares. As long as the empire of `z_k` has diameter `< ℓ_0`, it has had fewer than `ℓ_0^2` mergers, and it merges at rate at least `f(1)`. No merger concerns two of these empires, as the squares are separated. If `N_k(t)` counts the mergers of the empire of `z_k`, then the product of the `exp(-N_k(t) + f(1)t/2)`, each set to 0 when the diameter reaches `ℓ_0`, is a supermartingale. So all `m` diameters are still `< ℓ_0` at `t_0` with probability at most `exp(m(ℓ_0^2 - f(1)t_0/2)) = e^{-mℓ_0^2}`. Summing over the cells gives `(ℓ_0^2 e^{-ℓ_0^2})^m ≤ ℓ_0^{-7m}`.

## 7. One phase

Write `ℓ = ℓ_i`, `ℓ' = ℓ^2`, `H = H_i`, `y = y_i`. An empire is *middle* if `ℓ ≤ diam < ℓ'` and *large* if `diam ≥ ℓ'`. Let `b` be a square of level `i+1`, and `3b`, `5b` the squares with the same centre and 3 and 5 times the side.

**The good event `G_b`** (known at time `t_i`): among the squares of level `i` that meet `5b` there are no three separated bad ones. On `G_b` the bad squares that meet `5b` lie in at most two squares of side `19ℓ`. If these have distance less than `4H`, we take one square that contains both. So there is a set `V`, empty or one square or two squares of distance `≥ 4H`, with sides at most `5H`, such that `U_i ∩ 5b ⊂ V`.

On `5b` put `φ = φ_1 φ_2` with

`φ_1(z) = exp(-40 log ℓ · dist(z,3b)/ℓ')`, `φ_2(z) = min(1, exp((dist(z,V) - H)/ℓ))`,

and `φ = 0` outside `5b`. Let `ε_0 = e^4 ℓ^-40`. For large `ℓ`:

(11) inside `5b`, `φ` changes at most by the factor `e^{2a/ℓ}` over a distance `a`;

(12) if `φ(z) > ε_0`, then `dist(z,V) ≥ 4ℓ`, and `z` has distance at least `20H` from the outside of `5b`.

For `t_i ≤ t ≤ t_{i+1}` let `ψ(A) = max{φ(z) : z ∈ A \ D_i}` (0 if there is no such `z`), and

`Q_b(t) = 1_{G_b} Σ ψ(A)` over the middle empires at time `t`.

**`Q_b` never increases.** Cells of dust at time `t` are in `D_i`. So if two dust empires merge, the result has `ψ = 0`; if dust joins a middle empire `A`, then `ψ(A)` stays, or the result is large and `ψ(A)` is lost. If two middle empires merge, the larger value stays or both are lost.

**Lemma 7.** Let `A` be a middle empire at time `t` with `ψ(A) > e ε_0`. Then there are empires `B ≠ A`, each of them large or middle with `ψ(B) ≥ e^-2 ψ(A)`, whose common sides with `A` number at least `x_i` in total.

*Proof.* *A good place on the outer border.* Let `z ∈ A \ D_i` with `φ(z) = ψ(A)`. We walk from `z`, one cell at a time. If `dist(z,V) < H`, then this comes from one square of `V`; we first walk straight away from it until the distance is `H`. This takes at most `H` steps and `φ_2` does not fall. Now `φ_2 = 1`. Next we walk horizontally, in a direction in which the distance to `3b` does not grow for at least `1.5 ℓ'` steps (there is one, since `3b` has side `3ℓ'`). When we meet the set of cells at distance `< H` from a square of `V`, we walk around it at distance `H` and return to our row. On the whole walk `φ_2` never falls, and `dist(·,3b)` grows by at most `15H`, so `φ ≥ φ(z) exp(-600 H log ℓ/ℓ') ≥ e^-1 φ(z)`. The walk ends at distance more than `ℓ'` from `z`. Let `Â` be `A` together with the bounded components of its complement (on the torus: all components except the one that contains the outside of a square of side `ℓ'` around `A`). `Â` has the diameter of `A`, so the walk leaves `Â`. Let `z'` be the last cell before it leaves `Â` for the first time. Then `z' ∈ A`, because bounded components have no common side with the outer one. So `φ(z') ≥ e^-1 ψ(A) > ε_0`, and `z'` has a side on the outer border of `A`.

*The border near `z'`.* The sides between `Â` and its complement form a simple closed circuit in the dual lattice, since both sets are connected. It goes around a set of diameter `≥ ℓ`, so if we follow it from the side at `z'`, we come to distance `ℓ/4` from `z'`. Let `e_0, ..., e_p` be the sides up to that moment, and `o_k` the cell outside `Â` at `e_k`. Consecutive `o_k` are equal or *-neighbours. Suppose that fewer than `x_i` of the `o_k` are not dust at time `t`. Then the others form at most `x_i + 1` runs, and for large `ℓ` one run has diameter at least `ℓ/(10 x_i) = 4y`. It is a *-connected set in `D_i(t) ⊂ D_i`, so it lies in `U_i ∩ 5b ⊂ V`. But it is within `ℓ/4 + 2` of `z'`, and `dist(z',V) ≥ 4ℓ`. This is a contradiction. So at least `x_i` of the sides `e_k` belong to empires `B ≠ A` that are not dust.

*The value of `B`.* Let `B` be such an empire, not large, and `o ∈ B` one of the cells above. The part of `B` that is connected to `o` within distance `ℓ/5` of `o` has diameter at least `ℓ/5 ≥ y`. If it were contained in `D_i`, it would lie in `V`, which is again impossible. So `B` has a cell outside `D_i` within `ℓ/2` of `z'`, and by (11) `ψ(B) ≥ e^-1 φ(z') ≥ e^-2 ψ(A)`. ∎

**Decay.** By (10), an empire `A` as in Lemma 7 merges with these `B` at total rate at least `g(x_i)`, and each time `Q_b` loses at least `e^-2 ψ(A)`. A merger is counted for at most two empires `A`. At most `25ℓ'^2` empires have `ψ > 0`. So with `κ = g(x_i)/15` and `ε = 25 ℓ'^2 e ε_0 = 25 e^5 ℓ^-36` the drift of `Q_b` is at most `-κ(Q_b - ε)`.

**Several squares.** Let `b_1, ..., b_m` be separated squares of level `i+1`. The squares `5b_k` have distances at least `5ℓ'`. A merger that changes `Q_{b_k}` involves a middle empire that meets `5b_k`. It cannot change two of the `Q_{b_k}`, since two adjacent middle empires together have diameter less than `2ℓ' + 1`. So with `t* = t_{i+1}` the product over `k` of the nonnegative processes

`e^{-κ(t* - t)} Q_{b_k}(t) + ε(1 - e^{-κ(t* - t)})`

is a supermartingale. Since `κ(t_{i+1} - t_i) = 40 log ℓ` and `Q_b(t_i) ≤ 25ℓ'^2`,

(13) `E[Π_k Q_{b_k}(t_{i+1}) | past up to t_i] ≤ (25 ℓ^4 ℓ^-40 + ε)^m ≤ (ℓ^-35)^m`.

**Bad luck.** Let `F_b` be the event that `G_b` holds and at time `t_{i+1}` some middle empire contains a cell `z ∈ 3b` with `dist(z,V) ≥ 2H`. As at the end of the proof of Lemma 7, this empire has a cell outside `D_i` within `ℓ/5` of `z`, so `Q_b(t_{i+1}) ≥ e^-1`. By (13) and Markov's inequality for the product,

(14) `P(F_{b_1} ∩ ... ∩ F_{b_m} | past up to t_i) ≤ (e ℓ^-35)^m ≤ (ℓ^-14/2)^m`.

## 8. The induction

**Lemma 8.** If a square `b` of level `i+1` is bad, then `G_b` fails or `F_b` happens.

*Proof.* Suppose that `b` is bad, `G_b` holds and `F_b` does not happen. There is a *-connected set `S ⊂ D_{i+1}` that meets `b` and has diameter `≥ y_{i+1} = ℓ^{3/2}`. A *-connected part `S'` of `S` in `3b` still has diameter `≥ ℓ^{3/2}`, because `ℓ^{3/2} ≤ ℓ'`. At time `t_{i+1}` each cell of `S'` lies in dust of level `i`, so in `D_i`, or in a middle empire, so within `2H` of `V`. The cells within `2H` of `V` lie in at most two squares of side `9H`. In one coordinate the projection of `S'` is an interval of length `≥ ℓ^{3/2}`. The two squares cover at most `18H` of it, and what is left contains an interval `J` of length at least `(ℓ^{3/2} - 18H)/3 ≥ y`. A path in `S'` from one end of `J` to the other contains a *-connected piece that stays over `J` and projects onto `J`. It avoids the two squares, so it lies in `D_i`. It has diameter `≥ y`, so it lies in `U_i ∩ 5b ⊂ V`. This is a contradiction. ∎

Let `b_1, ..., b_m` be separated squares of level `i+1`. If all are bad, then for some set `K` of indices `G_{b_k}` fails for `k ∈ K` and `F_{b_k}` happens for `k ∉ K`. If `G_{b_k}` fails for all `k ∈ K`, there are `3|K|` separated bad squares of level `i`, three for each `k`, each chosen among `25ℓ^2`. By (B_i) and (14),

`P(all bad) ≤ Σ_K ((25ℓ^2)^3 ℓ^-21)^{|K|} (ℓ^-14/2)^{m-|K|} ≤ (ℓ^-14)^m = ℓ_{i+1}^{-7m}`,

as `25^3 ℓ^-15 ≤ ℓ^-14/2` for large `ℓ`. This is (B_{i+1}).

## 9. End of the proof of (b)

Let `q_i = P(0 ∈ D_i, t_i < ζ)`. By the start of the induction `q_0 ≤ ℓ_0^-7`. Let `0 ∈ D_{i+1}` but `0 ∉ D_i`. Then the empire of 0 is middle at time `t_{i+1}`. Let `b` be the square of level `i+1` with `0 ∈ b`. Then `G_b` fails, or `F_b` happens, or `dist(0,V) < 2H`. In the last case there is a bad square of level `i` within `7H` of 0. There are at most `(600 log ℓ_i)^2` squares of level `i` so close. Hence

`q_{i+1} - q_i ≤ ℓ_i^-14 + (600 log ℓ_i)^2 ℓ_i^-7 ≤ ℓ_i^-6`,

and `q_i ≤ 2ℓ_0^-6` for all `i`. If `ζ > T`, then the empire of 0 is finite at time `T`, so `0 ∈ D_i(T) ⊂ D_i` for all large `i`. So `P(ζ > T) ≤ 2ℓ_0^-6`. The time `T` depends on `ℓ_0`. With `ℓ_0 → ∞` we get `P(ζ = ∞) = 0`. ∎

If the process is ergodic under translations, then `P(ζ ≤ T)` is 0 or 1, so there is an infinite empire at the fixed time `T`.

## 10. Where the hypotheses are used

* **Upper bound on `r`**: only in Proposition 5, for pairs with one empire of diameter less than `M`.
* **Lower bound on `r`**: at the start of the induction (every empire merges at rate at least `f(1)`) and in "Decay".
* **The plane**: Part A uses `3v` for the number of edges. Part B uses that the outer border of an empire is one circuit.
* **No monotonicity in `r`** is used, and no correlation inequality.

## 11. The smaller empire cannot be replaced by the larger one in (a)

**Proposition 9.** There is a nondecreasing `h` with `I(h) = ∞` such that the rates `r(A,B) = h(max(|A|,|B|))` give infinite empires at once: for all `δ > 0` and `N` the empire of 0 at time `δ` has at least `N` cells with probability tending to 1 as the torus grows. (So in the plane there is no process with these rates and only finite empires up to a positive time.)

*Proof.* Let `N_1 = 1` and `δ_k = 1/k`. Let `h = c_k` on `[N_k, N_{k+1})`, where `1 ≤ c_1 ≤ c_2 ≤ ...` and `N_{k+1} = N_k ⌈e^{c_k}⌉`. Each of these intervals contributes at least 1 to `I(h)`, so `I(h) = ∞` for every choice of the `c_k`. We choose `c_k` when `N_k` is known.

*Large empires exist somewhere, however large `c_k` is.* Take cells `z_1, ..., z_m` with mutual distances at least `3N_k`. As long as the empires of some of them have fewer than `N_k` cells, these empires are not adjacent, so they have no mergers in common, and each of them merges at rate at least `h(1) ≥ 1`. Each merger adds a cell. So the probability that all `m` empires have fewer than `N_k` cells at time `δ_k/2` is at most `(1 - p_k)^m`, where `p_k > 0` is the probability that a Poisson variable with mean `δ_k/2` is at least `N_k`. Choose `m` with `(1 - p_k)^m ≤ 2^-k`, and let `R_k` be such that the `m` cells can be placed within `R_k` steps of 0. Then `R_k` depends on `N_k` and `k` only.

*They swallow what is around them.* Let `E` be the empire of some `z_j` with at least `N_k` cells at time `δ_k/2`. Take a path of cells from `z_j` to 0 with at most `R_k` steps. As long as 0 is not in `E`, let `p` be the first cell of the path that is not in `E`. The empire of `p` is adjacent to `E`, and they merge at rate at least `c_k`. So 0 is in `E` after a time with mean at most `R_k/c_k`. Choose `c_k ≥ 2^{k+1} R_k/δ_k`. By Markov's inequality this time is at most `δ_k/2` with probability at least `1 - 2^-k`.

So for `k ≥ 1/δ` the empire of 0 has at least `N_k` cells at time `δ` with probability at least `1 - 2^{1-k}`. ∎

## 12. The logarithm of the larger empire still does not percolate

**Proposition 10.** Let `C_0 > 0` and `r(A,B) ≤ C_0 log(e + max(|A|,|B|))` on the tori. Then for every `T`, `sup_n P_n(diam of the empire of 0 at time T ≥ M) → 0` as `M → ∞`. So the same holds for every process in the plane that is a local limit of such processes on tori.

*Proof.* Let `s = 2^-15`, let `K` be as in Proposition 6 and `x = 10^-4`. Put `c = 64 C_0 log K / s`. Let `v` be a large integer, `u_0 = v log 4` and `u(t) = u_0 e^{ct}`. We may assume `n ≥ 10^4 K^2`. For `i = 0, 1, 2, ...` (the *levels*) let

* `𝓡_i` be the set of cells within distance `L_i = exp(2^{i+2} u(T))` of 0 (perhaps the whole torus);
* `θ_i` be the first time `t ≤ T` at which an empire of diameter `≥ exp(2^{i+1} u(t))` meets `𝓡_i`, and `θ_i = ∞` if there is none;
* `M^i_j = K^j 4^{2^i v}`, and `t^i_j` the time with `2^i u(t^i_j) = log M^i_j`, that is `2^i u(t^i_j) = 2^i u_0 + j log K`. So `t^i_0 = 0`.

*The product bound on level `i` holds until `θ_{i+1}`.* Fix `i` and leave it out of the notation. We claim: for all `j` with `t_j ≤ T` and `M_j^2 ≤ n`, and all separated squares `b_1, ..., b_m` of side `M_j` at distance at least `8M_j` from the outside of `𝓡_{i+1}`,

(15) `E[Π_k X^{M_j}_{b_k}(t_j); t_j < θ_{i+1}] ≤ x^m`.

For `j = 0` this is clear, since `X^{M_0}_b(0) = 1/M_0 ≤ x` for large `v`. The step from `j` to `j+1` is Proposition 6, with the processes killed at `θ_{i+1}`; all squares and states used for `b_k` lie within `4M_{j+1}` of it, so they are in the region where (15) is known. We have to check the rates. Let `A ⊂ Λ_k` have diameter less than `M_{j+1}`, and let `B` be adjacent to `A`. Before `θ_{i+1}`, both have diameter less than `exp(2^{i+2} u(t))`, so at most `exp(2^{i+3} u(t))` cells, and for `t ≤ t_{j+1}` the rate is at most

`F = 16 C_0 2^i u(t_{j+1}) ≤ 32 C_0 2^i u(t_j)`,

because `u(t_{j+1}) = u(t_j) + 2^{-i} log K ≤ 2u(t_j)`. The step has length `t_{j+1} - t_j = (1/c) log(u(t_{j+1})/u(t_j)) ≤ 2^{-i} log K/(c u(t_j))`. So `F (t_{j+1} - t_j) ≤ 32 C_0 log K / c = s/2`, as needed in Proposition 5.

*Stopping in between.* The same argument with optional stopping gives, for every stopping time `ϑ` with values in `[t_j, t_{j+1}]`,

(16) `E[Π_k X^{M_{j+1}}_{b_k}(ϑ); ϑ < θ_{i+1}] ≤ x^m`

for separated squares of side `M_{j+1}`, since Proposition 5 only uses that a product of values `V` is a nonnegative supermartingale.

*A huge empire on level `i` is very unlikely before one on level `i+1`.* Let `t_j ≤ θ_i ≤ t_{j+1}`, `θ_i ≤ T` and `θ_i < θ_{i+1}`. At time `θ_i` an empire `B` of diameter at least `exp(2 · 2^i u(t_j)) = M_j^2` meets `𝓡_i`; in particular `M_j^2 ≤ n`. In the grid of squares of side `M_{j+1} = K M_j` it meets at least `M_j/K` squares. As in the proof of Proposition 6 there is a set `S` of `N = ⌈M_j/(361K)⌉` separated squares that all meet `B`, connected for the relation "index distance at most 19", containing a square that meets `𝓡_i`. All of them have `X ≥ 1`, and they lie well inside `𝓡_{i+1}`, as `M_j^2 ≤ L_i^{1/2}` and `L_{i+1} = L_i^2`. There are at most `9L_i^2` choices for the first square and `5000^N` for `S`. By (16) with `ϑ = θ_i ∧ t_{j+1}`, and `5000x = 1/2`, this has probability at most `9 L_i^2 2^{-N}`. Sum over the at most `2^i u(T) + 1` values of `j`, with `M_j ≥ exp(2^i u_0)`:

`P(θ_i ≤ T, θ_i < θ_{i+1}) ≤ η_i := 9 (2^i u(T) + 1) exp(2^{i+3} u_0 e^{cT}) 2^{-exp(2^i u_0)/(361K)}`.

*End.* If `θ_i ≤ T`, then `θ_i < θ_{i+1}` or `θ_{i+1} ≤ T`. On the torus no empire has diameter more than `n`, so `θ_i = ∞` for large `i`. Hence `P(θ_0 ≤ T) ≤ Σ_i η_i`. This bound does not depend on `n`, and it tends to 0 as `u_0 → ∞`, because the last factor of `η_i` beats the others. If `θ_0 > T`, then the empire of 0 has diameter less than `exp(2u_0 e^{cT})` at time `T`. ∎

*Remark.* For a process in the plane that is only known to have these rates, the proof gives `P(θ_0 ≤ T) ≤ Σ_i η_i + liminf_i P(θ_i ≤ T)`. The last term stands for empires that come in from infinity. With rates that depend on the larger empire this cannot be excluded by local bounds alone.
