---
rg: 2
id: rates-of-the-larger-empire-proof
kind: route
title: "No percolation: all levels of size at once, from the highest one down; percolation at once: jumps so steep that rare large empires swallow everything around them"
target: rates-of-the-larger-empire
requires: [empires-percolate-iff-the-osgood-integral-is-finite]
---

This proof uses Propositions 3 to 6 of `empires-percolate-iff-the-osgood-integral-is-finite-proof`, called [E] below.

## 0. Setting and results

As in [E]: cells are unit squares, `|A|` is the number of cells of `A`, `diam(A)` the side of the smallest square that contains `A`, distances are in the maximum norm. We work on the tori `(Z/nZ)^2`. At time 0 every cell is an empire. For a nondecreasing `h: [1,∞) → (0,∞)` let `I(h) = ∫_1^∞ dx/(x h(x))` and `φ(v) = h(e^v)` for `v ≥ 0`. For `c > 0` let `Φ^c_t(a)` be the value at time `t` of the solution of `v' = c φ(v)`, `v(0) = a`.

**Condition (R).** `I(h) = ∞`; there is `D` with `φ(2v) ≤ D φ(v)` for `v ≥ 1`; and for all `c, T > 0`, as `a → ∞`,

(1) `log Φ^c_T(a) / a → 0`,

(2) `max { φ(z)/z : a ≤ z ≤ Φ^c_T(a) } / φ(a) → 0`.

(As `I(h) = ∫_0^∞ dv/φ(v) = ∞`, the solutions exist for all times.)

**Theorem 1.** Let `h` satisfy (R), and let adjacent empires merge at intensities `r(A,B) ≤ h(max(|A|,|B|))`, which may depend on everything, also on the past. Then for every `T`

`sup_n P_n(diam of the empire of 0 at time T ≥ M) → 0` as `M → ∞`.

**Corollary 2.** This holds if for large `x`, with some `k ≥ 1` and `C`, `h(x) ≤ C log_1 x · log_2 x ··· log_k x`, where `log_1 = log` and `log_{i+1} = log log_i`. On the other hand, if `r ≥ c log_1 L ··· log_{k-1} L · (log_k L)^{1+ε}` for large `L`, and `r ≥ c > 0` always, then there is percolation, by part (b) of [E].

**Theorem 3.** There is a nondecreasing `h` with `I(h) = ∞` such that the rates `r(A,B) = h(max(|A|,|B|))` give infinite empires at once: for all `δ > 0` and `N`, the empire of 0 at time `δ` has at least `N` cells with probability tending to 1 as `n → ∞`.

## 1. Proof of the corollary

Enlarge `h` to a nondecreasing function that equals `C log_1 x ··· log_k x` for large `x`. Then `φ(v) = C v log_1 v ··· log_{k-1} v` for large `v`, and `φ(2v) ≤ Dφ(v)` is clear. Write `Φ_T` for `Φ^c_T`.

*Case `k = 1`.* `φ(v) = Cv`, so `Φ_T(a) = a e^{cCT}`, and (1), (2) are clear.

*Case `k ≥ 2`.* Put `y = log_{k-1} v`. Then `y' = v'/(v log_1 v ··· log_{k-2} v) = cC log_{k-1} v = cC y`. So `log_{k-1} Φ_T(a) = p log_{k-1} a` with `p = e^{cCT}`. Let `exp_j` be the inverse of `log_j`. Then `log Φ_T(a) = exp_{k-2}(p log_{k-1} a)`, and `a = exp_{k-2}(exp(log_{k-1} a))`. For `k = 2` this says `log Φ_T(a) = p log a`. For `k ≥ 3` it is `exp_{k-2}(py)` against `exp_{k-2}(e^y)`, `y = log_{k-1} a`. For large `y` we have `py ≤ e^y/4`, and `exp_j(u)^2/exp_j(4u) → 0` as `u → ∞` for each `j ≥ 1`. So in all cases `(log Φ_T(a))^2/a → 0`. This gives (1). For (2), `φ(z)/z = C log_1 z ··· log_{k-1} z ≤ (log z)^2` for large `z`, and this is at most `(log Φ_T(a))^2 = o(a) = o(φ(a))`. ∎

## 2. One step of [E], with killing

Let `s = 2^-15`, let `K` be the constant of [E, Proposition 6], and `x = 10^-4`. For a square `b` of side `M`, `X^M_b(t)` is the sum of `min(1, diam(C)/M)^3` over the empires `C` that meet `b` at time `t`. Squares of side `M` are separated if their distances are at least `9M`.

**Lemma 4.** Let `n ≥ 100KM`, let `𝓡` be a set of cells, `θ` a stopping time and `t < t'`. Suppose that during `[t,t']` and before `θ` any two adjacent empires that both meet `𝓡`, one of them of diameter less than `KM`, merge at intensity at most `F`, and `F(t'-t) ≤ s/2`. Suppose that

`E[Π_k X^M_{b_k}(t); t < θ] ≤ x^m`

for all `m` and all separated squares of side `M` with distance at least `8M` from the outside of `𝓡`. Then for every stopping time `ϑ` with values in `[t,t']`

`E[Π_k X^{KM}_{b_k}(ϑ); ϑ < θ] ≤ x^m`

for all `m` and all separated squares of side `KM` with distance at least `8KM` from the outside of `𝓡`.

*Proof.* This is the proof of [E, Propositions 5 and 6]. The states and squares used there for `b_k` lie within `4KM` of `b_k`. So they lie in `𝓡`, with distance at least `4KM ≥ 8M` from its outside. An unlocked head has diameter less than `KM`, so before `θ` its rates are at most `F`. The product of the values `V` is a nonnegative supermartingale up to `θ`. It stays one if it is set to 0 at `θ`, and it can be stopped at `ϑ`. ∎

## 3. Proof of Theorem 1

Let `c = 2D^3 log K/s`. Let `q` be a large integer. For the *levels* `i = 0, 1, 2, ...` put

`a_i = (q + i) log 4`, `v_i(t) = Φ^c_t(a_i)`, `0 ≤ t ≤ T`.

**The levels stay close together.** For large `q`, all `i` and all `t ≤ T`

(3) `v_i(t) + log 4 ≤ v_{i+1}(t) ≤ 1.5 v_i(t)`, and `v_i(T) ≤ e^{0.1 a_i}`.

The last part is (1). As `φ` is nondecreasing, the difference of two solutions does not fall; this gives the first inequality. For the second, the time in which the flow goes from `v_i(t)` to `v_{i+1}(t)` does not depend on `t`. At `t = 0` it is at most `log 4/(cφ(a_i))`. Suppose `v_{i+1}(t) > 1.5 z` with `z = v_i(t)`. The flow needs at least the time `0.5z/(cφ(1.5z)) ≥ z/(2cDφ(z))` to go from `z` to `1.5z`. So `φ(z)/z ≥ φ(a_i)/(2D log 4)`. As `a_i ≤ z ≤ Φ^c_T(a_i)`, this contradicts (2) if `q` is large.

**Regions and huge empires.** Let `𝓡_i` be the set of cells within distance `L_i = exp(4v_i(T))` of 0 (perhaps the whole torus). By (3), `L_{i+1} ≥ 256 L_i`. Let `θ_i` be the first time `t ≤ T` at which an empire of diameter at least `exp(1.2 v_i(t))` meets `𝓡_i`, and `θ_i = ∞` if there is none.

**Scales of level `i`.** Let `M_j = K^j e^{a_i}` (a power of 4), and let `t_j` be the time with `v_i(t_j) = log M_j = a_i + j log K`. So `t_0 = 0`. We may assume `n ≥ (100K)^6`, and we use only `j` with `t_j ≤ T` and `M_j^{1.2} ≤ n`. Then `100KM_j ≤ 100K n^{5/6} ≤ n`.

*Claim.* For these `j` and all separated squares of side `M_j` with distance at least `8M_j` from the outside of `𝓡_{i+1}`

(4) `E[Π_k X^{M_j}_{b_k}(t_j); t_j < θ_{i+1}] ≤ x^m`.

For `j = 0` all empires are cells and `X = M_0^2 M_0^-3 = e^{-a_i} ≤ x`. For the step from `j` to `j+1` we use Lemma 4 with `𝓡 = 𝓡_{i+1}`, `θ = θ_{i+1}`. Let `t_j ≤ t ≤ t_{j+1}`, `t < θ_{i+1}`. Empires that meet `𝓡_{i+1}` have diameter less than `exp(1.2 v_{i+1}(t))`, so by (3) at most `exp(2.4 v_{i+1}(t)) ≤ exp(3.6 v_i(t))` cells. Also `v_i(t) ≤ v_i(t_j) + log K ≤ 2v_i(t_j)`. So the rates are at most

`φ(4 v_i(t)) ≤ φ(8 v_i(t_j)) ≤ F := D^3 φ(v_i(t_j))`.

The length of the step is `∫ dz/(cφ(z))` from `v_i(t_j)` to `v_i(t_j) + log K`, which is at most `log K/(cφ(v_i(t_j)))`. So `F(t_{j+1} - t_j) ≤ D^3 log K/c = s/2`. This proves the claim. Lemma 4 gives in the same way, for stopping times `ϑ` with values in `[t_j, t_{j+1}]` and squares of side `M_{j+1}`,

(5) `E[Π_k X^{M_{j+1}}_{b_k}(ϑ); ϑ < θ_{i+1}] ≤ x^m`.

**A huge empire of level `i` is very unlikely before one of level `i+1`.** Suppose `θ_i ≤ T`, `θ_i < θ_{i+1}` and `t_j ≤ θ_i ≤ t_{j+1}`. At time `θ_i` an empire `B` of diameter at least `exp(1.2 v_i(t_j)) = M_j^{1.2}` contains a cell `y` of `𝓡_i`. So `M_j^{1.2} ≤ n`.

For each cell `y` of `𝓡_i` fix a grid of squares of side `M_{j+1} = KM_j` around `y` that covers all cells within `n/4` of `y` and nothing beyond distance `n/4 + M_{j+1}`. (A grid of such squares need not fit the torus, and `B` may wind around it.) Let `B_y` be the connected part of `B` in this grid that contains `y`. It meets a connected set of at least `M_j^{0.2}/(4K)` squares. For if `B` leaves the grid, then `B_y` extends over at least `n/4 ≥ M_j^{1.2}/4` cells in one direction. If not, then `B_y = B`, which does not fit into a square of side less than `M_j^{1.2}`. As in [E, Proposition 6], the connected set contains a set `S` of `N = ⌈M_j^{0.2}/(1444K)⌉` separated squares, connected for the relation "index distance at most 19", one of which contains `y`. The grid is at most `n/2 + 2M_{j+1} + 1` cells wide and `n ≥ 100M_{j+1}`, so squares that are separated in the grid are separated on the torus.

For large `q` we have `M_j^{0.2} ≥ K`, so `diam(B) ≥ M_{j+1}`, and all squares of `S` have `X^{M_{j+1}} ≥ 1`. They lie within `M_j^{1.2} + M_{j+1} ≤ L_i` of `𝓡_i`, so they have distance at least `8M_{j+1}` from the outside of `𝓡_{i+1}`. There are at most `9L_i^2` choices for `y`, and then at most `5000^N` for `S`. We use (5) with `ϑ = max(t_j, min(θ_i, t_{j+1}))`, which is `θ_i` on the event in question. So the probability is at most `9L_i^2 (5000x)^N = 9 L_i^2 2^-N`. There are at most `v_i(T) + 1` values of `j`, and `M_j ≥ e^{a_i}`. So

`P(θ_i ≤ T, θ_i < θ_{i+1}) ≤ η_i := 9 (v_i(T) + 1) exp(8 v_i(T)) 2^{-exp(0.2 a_i)/(1444K)}`.

(If `t_{j+1} > T`, let `t_{j+1}` be replaced by `T`; the step only gets shorter.)

**End.** If `θ_i ≤ T`, then `θ_i < θ_{i+1}` or `θ_{i+1} ≤ T`. If `exp(1.2 a_i) > n`, then `θ_i = ∞`, since no empire has diameter more than `n`. Hence `P(θ_0 ≤ T) ≤ Σ_i η_i`. By (3), `v_i(T) ≤ e^{0.1 a_i}`, so the last factor of `η_i` beats the others, and `Σ_i η_i → 0` as `q → ∞`. The bound does not depend on `n`. If `θ_0 > T`, then the empire of 0 has diameter less than `exp(1.2 Φ^c_T(q log 4))` at time `T`. ∎

*Remark on the plane.* The theorem holds for every process in the plane that is a local limit of such processes on tori. For a process in the plane that is only known to have these rates, the proof gives `P(θ_0 ≤ T) ≤ Σ_i η_i + liminf_i P(θ_i ≤ T)`. The last term stands for empires that come in from infinity. If rates depend on the larger empire, local bounds alone do not exclude this.

## 4. Proof of Theorem 3

Let `N_1 = 1` and `δ_k = 1/k`. Let `h = c_k` on `[N_k, N_{k+1})`, where `1 ≤ c_1 ≤ c_2 ≤ ...` and `N_{k+1} = N_k ⌈e^{c_k}⌉`. Each of these intervals contributes at least 1 to `I(h)`, so `I(h) = ∞` for every choice of the `c_k`. We choose `c_k` when `N_k` is known.

*Large empires exist somewhere, however large `c_k` is.* Take cells `z_1, ..., z_m` with mutual distances at least `3N_k`. Empires of these cells that have fewer than `N_k` cells are not adjacent to each other. So, as long as they are that small, they have no mergers in common, and each merges at rate at least `h(1) ≥ 1`. Each merger adds a cell. So the probability that all `m` empires have fewer than `N_k` cells at time `δ_k/2` is at most `(1 - p_k)^m`, where `p_k > 0` is the probability that a Poisson variable with mean `δ_k/2` is at least `N_k`. Choose `m` with `(1 - p_k)^m ≤ 2^-k`, and let `R_k` be such that the `m` cells can be placed within `R_k` steps of 0. Then `R_k` depends on `N_k` and `k` only.

*They swallow what is around them.* Let `E` be the empire of some `z_j` with at least `N_k` cells at time `δ_k/2`. Take a path of cells from `z_j` to 0 with at most `R_k` steps. As long as 0 is not in `E`, let `p` be the first cell of the path that is not in `E`. The empire of `p` is adjacent to `E`, and they merge at rate at least `c_k`. So 0 is in `E` after a time with mean at most `R_k/c_k`. Choose `c_k ≥ 2^{k+1} R_k/δ_k`. By Markov's inequality this time is at most `δ_k/2` with probability at least `1 - 2^-k`.

So for `k ≥ 1/δ` and `n` large, the empire of 0 has at least `N_k` cells at time `δ` with probability at least `1 - 2^{1-k}`. ∎

## 5. Where it breaks for general `h` with infinite integral

The function of Theorem 3 violates `φ(2v) ≤ Dφ(v)` and (2). Condition (2) is used only in (3): neighbouring levels must not drift apart, since the rates of a level are bounded by the size of huge empires of the next one. Condition (1) is used because the region `𝓡_i` is as large as the empires of level `i` at the end, and the huge empires at early times must be unlikely in all of it. For the result itself `I(h) = ∞` and `φ(2v) ≤ Dφ(v)` are enough, by a different proof: see `regular-rates-percolate-iff-the-osgood-integral-is-finite`.
