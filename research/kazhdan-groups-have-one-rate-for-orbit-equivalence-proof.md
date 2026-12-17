---
rg: 2
id: kazhdan-groups-have-one-rate-for-orbit-equivalence-proof
kind: route
title: "Improve a true orbit equivalence scale by scale: property (T) repairs both cocycles by one factor, and augmenting paths repair the matching, paid in measure and not in distance"
target: kazhdan-groups-have-one-rate-for-orbit-equivalence
requires: []
---

## 0. Conventions and tools

`B_k` is the ball of radius `k` in the group in question. We let `S` and `S'` contain `e`.

**(T)** There is `κ` in `(0,1]` such that in every orthogonal representation of `G` every 1-cocycle `b` has the form `b(g) = gv - v` with `‖v‖ <= κ^(-1) max_s ‖b(s)‖` (Delorme). For an ergodic action on a probability space and `F` in `L²` this gives `‖F - ∫F‖ <= κ^(-1) max_s ‖sF - F‖`. For a set `E` with `μ(E) <= 1/2` it gives `μ(E) <= 2κ^(-2) max_s μ(sE Δ E)`. The same holds for `H`, with another `κ`.

**(0.1) Expansion.** *For every `T` there is `r`, which depends only on `T` and the groups, with `μ(B_r E) >= min(T μ(E), 7/8)` for all sets `E` and all ergodic actions of `G` or `H`.* As `μ(sE Δ E) = 2μ(sE \ E)`, (T) gives `μ(SE) >= (1 + κ²/4) μ(E)` for `μ(E) <= 1/2`. Let `μ(E) >= 1/2`, and let `D` be the complement of `SE`. Then `SD` does not meet `E`, and `μ(D) <= 1/2`. So the measure of the complement shrinks by the factor `1/(1 + κ²/4)` when `E` is replaced by `SE`.

## 1. One factor for all scales

A *system* is an ergodic action of `G` on a standard probability space `(X, μ)` with a cocycle `α` with values in some finitely generated group with a word metric `d` that is invariant from the left. The group is not fixed. A *section* is a measurable map `z` from `X` to this group. Put

    D_z(x) = max over s in S of d( z(sx), α(s,x) z(x) ).

With `f(x) = z(x)^(-1)` this is the maximum of the `|α^f(s,x)|`, where `α^f(g,x) = f(gx) α(g,x) f(x)^(-1)`.

**Lemma 1.** *Let `ε_0 = κ²/1000` and `C_0 = 201/κ²`. There is an integer `L >= 2`, depending on `G, S` only, such that in every system, for every section `z`, every integer `M >= 1` and `0 < ε <= ε_0` with `μ(D_z > M) <= ε`, there is a section `z'` with `μ(z' ≠ z) <= C_0 ε` and `μ(D_z' > LM) <= ε/4`.*

*Proof.* If not, there are for each `n` a system `(X_n, μ_n, α_n)` and `z_n, M_n, ε_n` for which `L = n` is not possible. Let `λ_n = nM_n`, and fix a free ultrafilter `𝔲`.

*The limit.* Let `X` be the ultraproduct of the sets `X_n`, with the Loeb measure `m` for which `m([A_n]) = lim μ_n(A_n)/ε_n`. `G` acts on it and preserves `m`. If `ε_n -> 0`, `m` may fail to be sigma-finite. This does no harm: we approximate only sets of finite measure by internal sets, and a square integrable field vanishes outside a sigma-finite set. For `x = [x_n]` let `T_x` be the set of all sequences `[y_n]` in the target groups, with the distance `lim d_n(y_n, y'_n)/λ_n` in `[0,∞]`; points at distance 0 are identified. `g` maps `T_x` to `T_(gx)` by `y_n -> α_n(g, x_n) y_n`. A sequence `q = [q_n]` of sections gives a point `q(x)` in every `T_x`; call it an *internal section*. `G` acts on these by `(gq)(x) = g(q(g^(-1)x))`. Let `z = [z_n]`, `Q = {gz : g in G}` and `Q_x = {q(x) : q in Q}`, a countable set.

*Invariant sets.* **If `m(X) = ∞`, an invariant set `A` of finite measure is null. If `m(X) < ∞`, then `m` is ergodic.** For `τ > 0` take an internal `[A_n]` with `m(A Δ [A_n]) < τ`. Then `μ_n(sA_n Δ A_n) <= 3τε_n` for almost all `n`. In the first case `ε_n -> 0`, so `μ_n(A_n) <= 1/2` and by (T) `μ_n(A_n) <= 6κ^(-2) τ ε_n`. So `m(A) <= (1 + 6κ^(-2))τ`. In the second case (T) gives in the same way that `μ_n(A_n)(1 - μ_n(A_n)) <= 3κ^(-2) τ ε_n`; let `τ -> 0`.

*An invariant vector.* Let `𝓗` be the space of square integrable fields `x -> η_x` in `ℓ²(Q_x)`, and `e_q` the field of the basis vectors at `q(x)`. Outside a set of measure 1 we have `d(z(sx), sz(x)) = 0` for all `s`, since `M_n/λ_n -> 0`. So the 1-cocycle `b(g) = e_(gz) - e_z` has `‖b(s)‖² <= 2`. By (T) there is an invariant field `w = e_z - v` with `‖v‖² <= 2/κ²`. Call `x` *good* if `|v_x| <= 1/10`. The set `E` of the other points has measure at most `200/κ²`, while `m(X) >= 1/ε_0 = 1000/κ²`. The function `|w|` is constant: if `m(X) = ∞`, the invariant sets `{ | |w| - 1 | > a }`, `a > 0`, lie in `{|v| > a}`, so they are null. At good points `|w| <= 1.1`. So for almost every `x` there is at most one `y` in `Q_x` with `w_x(y) >= 0.9`, because `2(0.9)² > (1.1)²`. At good points `y = z(x)` is such a point. The set of `x` that have one is invariant, and its complement lies in `E`. So the complement is null. Let `o(x)` be this `y`. Then `o(gx) = g o(x)`, and `o(x) = z(x)` at good points.

*Back to `X_n`.* Let `τ > 0` be small. `o(x)` is one of the countably many points `q(x)`, `q` in `Q`. We approximate finitely many of the sets where `o = q`, and the set `E`, by internal sets. This gives an internal set `E' = [E'_n]` with `m(E Δ E') < τ` and an internal section `q'` with `q' = o` on `E'` outside a set of measure `τ`. Let `z'_n = q'_n` on `E'_n` and `z'_n = z_n` elsewhere. Then `μ_n(z'_n ≠ z_n) <= C_0 ε_n` for almost all `n`. In the limit `z' = o` outside a set of measure `2τ`. As `o` is equivariant, `D_(z'_n) < λ_n = nM_n` outside a set of measure `3(|S|+1)τ ε_n`, for almost all `n`. For small `τ` this is less than `ε_n/4`. This contradicts the choice of `z_n`. ∎

**Proof of Theorem 2.** Let `z_0 = e` and choose an integer `M_0` with `μ(D_(z_0) > M_0) <= ε_0`. Let `ε_k = 4^(-k) ε_0`. Lemma 1 gives `z_1, z_2, ...` with `μ(D_(z_k) > L^k M_0) <= ε_k` and `μ(z_(k+1) ≠ z_k) <= C_0 ε_k`. So for almost every `x` the sequence `z_k(x)` is constant from some `k` on. Let `z(x)` be this value. Then `μ(z ≠ z_k) <= 2C_0 ε_k`, hence `μ(D_z > L^k M_0) <= (1 + 2(|S|+1)C_0) ε_k`. Take `q <= 1` with `L^q <= 2`. Then `D_z^q` is integrable. By the cocycle identity the same holds for all `g`. ∎

## 2. One step for an orbit equivalence

Let `ρ` be an action of `G` and `σ` an action of `H`, on the same space `(X, μ)` and with the same orbits; different spaces are first identified by any orbit equivalence. We write `Y` for `X` when `σ` acts. On an orbit let `d_ρ(x, ρ_g x) = |g|` and `d_σ(y, σ_h y) = |h|`; these are metrics. An *orbit equivalence* is now a measure preserving isomorphism `θ: X -> Y` with `θ(x)` in the orbit of `x`. Its cocycles are given by

    θ(ρ_g x) = σ_(α(g,x)) θ(x),        θ^(-1)(σ_h y) = ρ_(β(h,y)) θ^(-1)(y).

*Constants.* Let `L`, `C_0`, `ε_0` serve in Lemma 1 for `(G,S)` and for `(H,S')`. Choose in this order, depending only on the groups:

- `K = 8 max(|S|,|S'|) + 8`, `T = 8C_0 K + 4`, and `r` from (0.1);
- `n` with `4^(-n) <= 1/8` and `|B_r| 4^(-n) <= 1/(2K)` for both groups;
- `L_1 = (2r+1) L^n` and `ε_1 = min(ε_0, 1/(32 C_0))`.

**Lemma 2.** *Let `0 < ε <= ε_1`, `M >= 1` an integer, and let `θ` be an orbit equivalence such that `max_s |α(s,.)| > M` and `max_t |β(t,.)| > M` only on sets of measure at most `ε`. Then there is an orbit equivalence `θ'` with the same property for `L_1 M` and `ε/4`, and `μ(θ' ≠ θ) <= C_2 ε log(2/ε)`, where `C_2` depends only on the groups.*

*Proof.* **The maps `p` and `q`.** Apply Lemma 1 `n` times to `α`, starting with the constant section `e`. This gives `p(x) = σ_(f(x)) θ(x)` with

- `p = θ` outside a set `A` with `μ(A) <= 2C_0 ε`;
- `p(ρ_g x) = σ_(a(g,x)) p(x)`, `a = α^f`, and `|a(s,x)| <= L^n M` for all `s`, for `x` outside a set `U` with `μ(U) <= 4^(-n) ε`.

In the same way `β` gives `q: Y -> X` with `q = θ^(-1)` outside `A'`, `q(σ_h y) = ρ_(b(h,y)) q(y)`, and `|b(t,y)| <= L^n M` for `y` outside `U'`, with the same bounds. Let `X_0` be the set of all `x` with `x` not in `A` and `θ(x)` not in `A'`. Its complement has measure at most `4C_0 ε <= 1/8`. For `x` in `X_0` we have `p(x) = θ(x)` and `q(θ(x)) = x`.

**Edges.** Let `R = r L^n M`. Call `(x,y)` an *edge* if `d_σ(p(x),y) <= R` and `d_ρ(q(y),x) <= R`. The number of edges at a point is bounded. For `F` in `X` let `N(F)` be the set of all `y` that have an edge with a point of `F`; define `N'(E)` for `E` in `Y` in the same way.

**(2.1)** *If `μ(F) >= ε/K`, then `μ(N(F)) >= min(2μ(F), 3/4)`. The same holds for `N'`.*

Let `F'` be the set of all `x` in `F` with `ρ_g x` not in `U` for all `g` in `B_r`. Then `μ(F') >= μ(F) - |B_r| 4^(-n) ε >= μ(F)/2`. Let `x` be in `F'`, `g` in `B_r` and `ρ_g x` in `X_0`, and put `y = θ(ρ_g x) = p(ρ_g x)`. Then `d_σ(p(x),y) = |a(g,x)| <= r L^n M`, by the cocycle identity along a path from `e` to `g` in `B_r`, and `d_ρ(q(y),x) = d_ρ(ρ_g x, x) <= r`. So `(x,y)` is an edge. Hence `N(F)` contains `θ(B_r F' ∩ X_0)`, and

    μ(N(F))  >=  min(T μ(F)/2, 7/8) - 4C_0 ε.

As `4C_0 ε <= 4C_0 K μ(F)`, `T/2 = 4C_0 K + 2` and `4C_0 ε <= 1/8`, this is at least `min(2μ(F), 3/4)`. For `N'` let `E'` be the set of all `y` in `E` with `σ_h y` not in `U'` for all `h` in `B_r`. Let `y` be in `E'` and `σ_h y = θ(x)` with `h` in `B_r` and `x` in `X_0`. Then `d_σ(p(x),y) = d_σ(σ_h y, y) <= r` and `d_ρ(q(y),x) = d_ρ(q(y), q(σ_h y)) = |b(h,y)| <= r L^n M`. The rest is the same.

**Augmenting paths.** A *matching* is a measure preserving partial isomorphism `ϑ` from `X` to `Y` all of whose pairs `(x,ϑ(x))` are edges. The restriction of `θ` to `X_0` is one. The free points of `X` and those of `Y` always have the same measure. An *augmenting path* for `ϑ` starts at a free point of `X`, goes by an edge to `Y`, back by a pair of `ϑ`, and so on, and ends at a free point of `Y`.

**(2.2)** *If the free points of `X` have measure at least `ε/K`, there is an augmenting path with at most `l = C_3 log(2/ε)` edges. `C_3` depends only on the groups.*

Let `F_0` be the set of free points of `X` and `F_(i+1) = F_0 ∪ ϑ^(-1)(N(F_i))`. If some `N(F_i)` contains a set of positive measure of free points of `Y`, we are done. If not, then `μ(F_(i+1)) >= μ(N(F_i)) >= min(2μ(F_i), 3/4)` by (2.1). So `μ(N(F_i)) >= 3/4` for some `i <= log_2(K/ε) + 1`. In the same way let `E_0` be the set of free points of `Y` and `E_(i+1) = E_0 ∪ ϑ(N'(E_i))`, until `μ(E_m) >= 3/4` for some `m` of the same size; if before that some `N'(E_i)` contains a set of positive measure of free points of `X`, we are done as well. Then `N(F_i)` and `E_m` have common points. From such a point one goes back to a free point of `X`, and forward to a free point of `Y`. This is an alternating walk. A shortest one is a path, since points of `Y` are always entered by an edge and points of `X` by a pair of `ϑ`, so that loops can be cut out.

**Flipping.** The paths with at most `l` edges can be coloured with countably many colours such that two paths of the same colour have no common point. Go through the colours, each one infinitely often, and exchange along every path that is augmenting at that moment. Matched points stay matched. Each exchange uses up one free point of `X` and changes the partner of at most `l` points of `X`. At the start the free points have measure at most `4C_0 ε`. So the measures of all changes have a sum of at most `4C_0 ε l`. By Borel and Cantelli almost every point changes its partner only finitely often, and the limit is a matching without augmenting paths of at most `l` edges. By (2.2) its free points have measure less than `ε/K` on each side. Match them in any way inside the orbits, which is possible since the action is ergodic. This gives `θ'`.

**The bounds.** `θ' = θ` outside a set of measure at most `4C_0 ε (l+1)`. If `x` and all `ρ_s x` are matched by edges and `x` is not in `U`, then for the first cocycle `α'` of `θ'`

    |α'(s,x)| = d_σ(θ'(x), θ'(ρ_s x))  <=  R + |a(s,x)| + R  <=  (2r+1) L^n M  =  L_1 M.

The other `x` have measure at most `(|S|+1) ε/K + 4^(-n) ε <= ε/4`. The same holds for `β'`, with `q` in place of `p`. ∎

## 3. Proof of Theorem 1

Let `θ_0` be the identity. Choose an integer `M_0` such that the assumption of Lemma 2 holds for `θ_0`, `ε_1` and `M_0`. For `k >= 1` let `ε_(k+1) = ε_k/4`, and let `M_k = L_1^k M_0` for `k >= 0`. Lemma 2 gives orbit equivalences `θ_1, θ_2, ...` such that the cocycles of `θ_k` are longer than `M_k` only on sets of measure at most `ε_(k+1)`. The sum of the numbers `ε_k log(2/ε_k)` is finite. So for almost every `x` the sequence `θ_k(x)` is constant from some `k` on, and for almost every `y` the sequence `θ_k^(-1)(y)`. Hence the limit `θ` is an orbit equivalence. Its cocycles are longer than `M_k` for some generator only on sets of measure at most

    ε_(k+1) + (max(|S|,|S'|) + 1) Σ over j > k of C_2 ε_j log(2/ε_j)   <=   C (k+1) 4^(-k).

So for every `c <= 1` with `c < log 4 / log L_1` the power `t^c` of both cocycles is integrable for the generators, and then for all elements, as `t^c` is subadditive. `L_1` depends only on the groups. The integrals depend on `M_0`, that is, on the two actions. ∎

## 4. Where property (T) is used

In Lemma 1 and in (0.1), for both groups. The freedom to choose `M_0` for each pair of actions is the point where uniformity over the actions is given up. It costs nothing, since only finiteness of the integrals is claimed.
