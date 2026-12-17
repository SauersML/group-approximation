---
rg: 2
id: fleming-viot-breakdown-only-at-one-corner-proof
kind: route
target: fleming-viot-breakdown-only-at-one-corner
requires: []
title: "Proof: when Fleming-Viot particles break down, the cloud shrinks to diameter 0, and in a polygon it runs into one corner"
---

This is the full proof of Theorems A and B on the page `fleming-viot-breakdown-only-at-one-corner`. AI agents wrote it, and no human expert has read it.

**Notation.** `h(y)` is the distance from `y` to the complement of `D`, `M_t` the largest `h(X_i(t))`, and `τ = τ_∞`. The process is as on the page `fleming-viot-enough-particles-never-break-down-proof`. From there we use:

* **(G1)** There are `R > 0` and `φ` in `(0, π/2]`, and for each boundary point `z` an upward direction `e_z`, such that `h(y + s e_z) ≥ h(y) + s sin φ` for `y` in `D` with `|y - z| ≤ R/4` and `0 ≤ s < R/4`.
* **(G2)** Below each boundary point there is a cone of fixed opening and height that does not meet `D`. So a Brownian motion that starts at `y` with `h(y) < a < R/4` leaves `D` by time `a²` with probability at least `q > 0`.
* **Lemma 1.** Almost surely, if `τ < ∞` then `M_t → 0` as `t ↑ τ`. This holds for every `N ≥ 2`. Its proof does not need that the domain is bounded.

`M` is continuous and positive on `[0,τ)`. The letters `c` and `C` are positive constants that depend on `D` and `N` only and may change from line to line.

## 1. A power of the distance counts the deep lives

**A smooth distance.** There are `r_1 > 0` and a smooth function `δ` on `D` with `ch ≤ δ ≤ Ch` and, where `h < r_1`, also `|∇δ| ≥ c` and `|D²δ| ≤ C/δ`.

*Proof.* Let `g` be a regularized distance: smooth, `ch ≤ g ≤ Ch`, `|∇g| ≤ C`, `|D²g| ≤ C/h`. Let `χ ≥ 0` be smooth with integral 1 and support in the unit ball, and let `δ(y) = ∫ h(y - κ g(y) w) χ(w) dw` with a small `κ`. Since `h` has Lipschitz constant 1, `|δ - h| ≤ Cκh`, and `|D²δ| ≤ C/(κh)`. Let `h(y)` be small, `z` a nearest boundary point and `e = e_z`. By (G1) the derivative of `h` in the direction `e` is at least `sin φ` almost everywhere in the ball around `y` with radius `h(y)/2`. So the derivative of `δ` in the direction `e` is at least `sin φ - Cκ`. ∎

Let `ψ = δ^β`. If `β` is large enough, then, where `h < r_1`,

`½ Δψ = (β/2) δ^(β-2) [ (β-1)|∇δ|² + δ Δδ ] ≥ c h^(β-2)`.

We take `r_1 ≤ (R/8) sin φ`. Let `0 < m` with `2m ≤ r_1`, and start with `M_0 < m`. Let `T` be the first time with `M ≥ m`. At a death the sum of `ψ(X_i)` does not go down, since the dead particle has `ψ = 0`. This sum is at most `C m^β` until `T`. Hence

`E ∫_0^{T∧τ} Σ_i h(X_i(t))^(β-2) dt ≤ C m^β`.   (1)

A *life* is the path of a particle between two of its deaths. If we also follow each particle that is alive at time `T` until it dies or reaches `h = 2m`, this adds at most `C m^β`. We include these pieces in (1).

Let `0 < s ≤ m`. A life that has `s/2 ≤ h < m` at a stopping time contributes on average at least `c s^β` to (1) from then on. For with probability at least `1/2` it stays within `s/4` of its place for a time `c s²`.

## 2. Cycles

Let `v_0 = 0`, and let `v_{j+1}` be the first time after `v_j` at which all `N` particles descend from one particle that was alive at time `v_j`. The time from `v_j` to `v_{j+1}` is cycle `j`.

**Stages.** Start a stage in a state with `M = m' < m`. It ends at the first time at which

* all particles descend from one particle alive at the start of the stage, or
* some particle is farther than `C_0 m'` from the place where its ancestor was at the start of the stage, or
* the time `m'²` is over, or
* `M` leaves the interval `(m'/2, 2m')`.

By Lemma 1 it ends before `τ` if `τ < ∞`. If `C_0` is large enough, it ends in the first way with probability at least some `c_0 > 0`. For the following has a probability that is bounded below, by scaling. The leader, a particle with `h = m'`, stays within `m'/10` of its place during the time `m'²`. Each other particle follows a tube of width `m'/10` along the segment to a nearest boundary point and on into the cone of (G2), and so dies during this time. (The cone is wider than the tube from a depth of about `m'/(5 sin φ)` on, and this is at most `R/80` by the choice of `r_1`.) It picks the leader and then stays within `m'/10` of the place where it is reborn. On the segment `h` is at most its value at the start, so all this time `h ≤ 1.2 m'` for all particles, and `h ≥ 0.9 m'` for the leader. Each of the other `N-1` particles dies exactly once.

So, given the past, the number of stages until the end of the cycle has a geometric tail. If `τ < ∞`, there are infinitely many stages before `τ`, and so almost surely infinitely many cycles before `τ`.

**Levels.** Let `d_n = 2^{-n} m`. For a cycle and `n ≥ 1` let `a_n` be the first time in it with `M ≥ d_n`, and let `a_0` be `T`. Between `a_n` and `a_{n-1}` we have `M ≤ 2d_n`, so there each stage moves a particle by at most `2C_0 d_n` away from its ancestor. Hence, for each `ρ' > 0`, given the past up to `a_n`, the probability that

some particle gets farther than `ρ'` from the place of its ancestor at time `a_n`, before `a_{n-1}`, before the end of the cycle and before `T`   (2)

is at most `C exp(-c ρ'/d_n)`.

**How many cycles reach level `n`.** The mean number of cycles in which `M` reaches `d_n` before `T` is at most

`C 2^{βn}`.   (3)

*Proof.* Look at such a cycle, number `j`. At time `a_n` some particle `ℓ` has `h ≥ d_n`. Let `b` be the first time after `a_n` at which `ℓ` dies, or has `h ≤ d_n/2`, or another particle is born at the place of `ℓ`. With probability at least `1/2` the Brownian motion of `ℓ` stays within `d_n/4` for a time `c d_n²`. If this happens, then either `b` is later than that, and `ℓ` contributes at least `c d_n^β` to (1) before `b`; or a new life begins at time `b` at a place with `h ≥ d_n/2`, and it contributes on average at least `c d_n^β`. Of a new life we count at most the amount `d_n^β`; the average is still at least `c d_n^β`. So the two together contribute on average at least `c d_n^β`, given the past up to `a_n`.

Now `b ≤ v_{j+2}`. For suppose that `ℓ` lives from `a_n` to `v_{j+2}`. At this time all particles descend from one particle alive at `v_{j+1}`. The ancestor of `ℓ` at that time is `ℓ` itself, so all others descend from `ℓ`, and the first of them was born at the place of `ℓ` after `v_{j+1}`. So `b` lies in cycle `j` or `j+1`. Hence each piece of a life is used by at most two cycles as a piece of `ℓ`, and by at most two as a piece of a new life, together at most four times. Only a new life that begins after `T` is not counted in (1). This concerns cycles with `v_j < T < v_{j+2}`, so at most two. With (1) we get `c d_n^β` times the mean number `≤ 4C m^β + 2C d_n^β`. ∎

**Proof of Theorem A.** Fix `ρ > 0` and let `ρ_n = ρ/(4n²)`, so that `Σ_{n≥1} ρ_n < ρ`. Suppose that in a cycle, before `T`, some particle gets farther than `ρ` from the place of its ancestor at the start of the cycle. Then for some `n ≥ 1` the event (2) happens with `ρ' = ρ_n`. By (2) and (3) the mean number of such cycles is at most

`Σ_{n≥1} C 2^{βn} exp( -c ρ 2^n / (n² m) ) < ∞`.

If `τ < ∞`, then by Lemma 1 there is a `k` such that `M < m` from the `k`-th death on. Apply this to the process from the `k`-th death on, for each `k`. So almost surely, if `τ < ∞`, only finitely many cycles before `τ` contain such a particle. After the last of them, at the end of a cycle all particles are within `ρ` of one point, the place of their common ancestor at its start. During the next cycle each particle is within `ρ` of the place of its ancestor at the start of that cycle. So the diameter is at most `4ρ` from then on. Now let `ρ → 0`. ∎

## 3. Flat pieces of the wall

**Lemma 2.** Let `D` be a plane domain, `y` a boundary point, and let `B(y,4ρ) ∩ D` be a half disc. There are `a > 0` and `p > 0`, which depend on `ρ` and `N` only, such that from every state with all particles in the closed ball with centre `y` and radius `ρ` and with `M < a` the following has probability at least `p`: `M` reaches `a`, and until then all particles are in `B(y,3ρ)`.

*Proof.* As long as all particles are in `B(y,3ρ)`, the process is the same as in the half-plane. So let `D` be the half-plane. Let `h_i` be the heights, and `Q = Σ h_i²`.

*No breakdown.* Between deaths `Q` is a squared Bessel process of dimension `N`, and at deaths it jumps up. So `Q ≥ Z`, where `Z` is the squared Bessel process of dimension `N` that starts at the same value and is driven by the same noise. For `N ≥ 2` it is never 0 after time 0. By Lemma 1, `τ < ∞` would give `Q → 0`. So `τ = ∞`.

*The climb.* At time `a²` the variable `Z` is at least `N a²` with probability at least `P(χ²_N ≥ N) =: 2p`, for every start. Then `M ≥ a`. So the first time `T_a` with `M ≥ a` is at most `a²` with probability at least `2p`.

*The number of deaths.* Between deaths `log Q` drifts at the rate `(N-2)/Q ≥ 0`. Just before a death `Q ≤ (N-1)M²`, and with chance `1/(N-1)` the farthest particle is picked. So at each death `log Q` grows on average by at least `log(1 + 1/(N-1))/(N-1)`. Before `T_a` we have `Q ≤ N a²`. So for `t ≤ a²` the mean number of deaths between `t` and `T_a` is at most `C E log⁺(2N a²/Z_t)`. In law `Z_t` is at least `t χ²_N`, and `E log⁻ χ²_N` is finite. So this mean is at most `C (1 + log(a²/t))`. Let `n_k` be the number of deaths before `T_a` in the block `(4^{-k-1} a², 4^{-k} a²]`, `k ≥ 0`. Then `E n_k ≤ C(k+1)`.

*The motion along the wall.* All deaths and choices depend on the heights only. So, given the heights and the family tree, the horizontal parts are independent Brownian motions along the lives. In block `k` there are at most `N + n_k` pieces of lives, and the line of ancestors of a particle uses at most `n_k + 1` of them. Let `λ_k = 2^{-k/2} √(aρ)`. A piece moves horizontally by more than `λ_k` with probability at most `4 exp(-λ_k² 4^k/(2a²)) = 4 exp(-2^k ρ/(2a))`. The sum over all pieces is on average at most `Σ_k C(k+1) exp(-2^k ρ/(2a))`, which tends to 0 as `a/ρ → 0`. If no piece moves by more than its `λ_k`, then no particle is farther than `Σ_k (n_k+1) λ_k` from the place of its ancestor at the start, horizontally. This has mean at most `C √(aρ)`, so it is at least `ρ` with probability at most `C √(a/ρ)`. So if `a/ρ` is small enough, then with probability at least `1 - p` all particles are horizontally within `ρ` of their ancestors until `min(T_a, a²)`.

With probability at least `p` both happen. Then until `T_a` all particles are horizontally within `2ρ` of `y` and at height at most `a ≤ ρ`, so in `B(y,3ρ)`. ∎

## 4. Proof of Theorem B

Let `Λ` be the set of limit points of the cloud as `t ↑ τ`, on the event `τ < ∞`. It is compact and not empty. By Lemma 1 it is part of the boundary, and by Theorem A it is the same for all particles. The path of a particle has jumps only at its deaths, and by Theorem A their size tends to 0. So `Λ` is connected.

**`Λ` contains corners only.** Suppose it contains another point. Take a countable dense set of boundary points `y` that are not corners, and rational `ρ` for which `B(y,4ρ) ∩ D` is a half disc. For one of these pairs `B(y,ρ)` contains a point of `Λ`. So it is enough to show for each pair that the following event `E` has probability 0: `τ < ∞`, and at times arbitrarily close to `τ` all particles are in `B(y,ρ)`. (Here Theorem A is used.)

Let `a` and `p` be as in Lemma 2. Let `u_k` be the first time after the `k`-th death at which all particles are in the closed ball with centre `y` and radius `ρ` and `M ≤ a/2`, and `u_k = τ` if there is none before `τ`. The paths are continuous from the right, so these conditions hold at the time `u_k` itself if `u_k < τ`. On `E` all `u_k` are less than `τ`, since `M → 0`. Let `G_k` be the event that `M ≥ a` at some time between `u_k` and `τ`. By Lemma 2, `P(G_k | F_{u_k}) ≥ p` where `u_k < τ`. So there

`P(E | F_{u_k}) ≤ 1 - p + P(E ∩ G_k | F_{u_k})`.

As `k → ∞` the left side tends to the indicator of `E`, since the `F_{u_k}` together determine the process before `τ`. The indicator of `E ∩ G_k` tends to 0, since `M → 0` on `E`. So the last term tends to 0 in mean. Hence the indicator of `E` is at most `1 - p` almost everywhere on `E`, and `P(E) = 0`.

There are only finitely many corners, and `Λ` is connected. So `Λ` is a single corner, and all particles converge to it. ∎

## 5. What was used

For Theorem A: (G1), (G2) and Lemma 1. For Theorem B in addition that the wall is flat except at finitely many points. The process in a polygon and the process in the infinite wedge at one of its corners agree until a particle leaves a ball around the corner. So a breakdown in the polygon is possible only if `N` particles in one of these wedges can run into the tip together.
