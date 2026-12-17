---
rg: 2
id: kazhdan-cocycles-are-integrable-proof
kind: route
title: "Choose the coordinates that no change improves (Ekeland); rescale distance and measure at a scale where they are still bad; there the target is a family of real trees, and property (T) in L^r for r slightly above 2 gives a fixed point that would improve them"
target: kazhdan-cocycles-are-integrable
requires: []
artifacts: []
---

## 0. Words and tools

A *system* is an ergodic action of `G` on a standard probability space `(X,μ)` with a cocycle `c` into `H`. We remove an invariant null set, so that the action is Borel and the cocycle identity holds everywhere. A *section* is a measurable `z: X -> H`. `d` is the word metric, invariant from the left, with integer values. The *displacement* of `z` is

    D_z(x) = max_(s in S) d( z(sx), c(s,x)z(x) ).

With `f(x) = z(x)^(-1)` it is the maximum of the `|f(sx)c(s,x)f(x)^(-1)|`. So we look for `z` with `∫ D_z^p <= C`. For two sections and `u = d(z,z')`

    |D_z(x) - D_z'(x)| <= u(x) + max_s u(sx).                                                   (0.1)

**(T1)** There is `κ in (0,1]` such that in every orthogonal representation of `G` every 1-cocycle `b` has the form `b(g) = gv - v` with `‖v‖ <= κ^(-1) max_s ‖b(s)‖` (Delorme). In particular there is a `K`, such that for every ergodic action and every `E` with `μ(E) <= 1/2`: `μ(E) <= K max_s μ(sE Δ E)`.

**(T2)** There is `r_0 > 2`, which depends only on `G`, such that for `2 <= r <= r_0` every isometric affine action of `G` on a closed subspace of a space `L^r(Y)`, `Y` standard and sigma-finite, has a fixed point (Fisher and Margulis; Bader, Furman, Gelander and Monod, arXiv:math/0506361, Theorem 1.3(3)). We use it for `L^r(X; 𝓗)`, where `𝓗 = (𝓗_x)` is a measurable field of separable Hilbert spaces over a measure space `X` on which `G` acts by orthogonal maps `𝓗_x -> 𝓗_gx`: *every 1-cocycle `b` in this space has the form `gv - v`.* Indeed the closed span `B` of the `b(g)` is separable and invariant, and its elements vanish outside a sigma-finite invariant set. A vector of `𝓗_x` is a Gaussian variable, and its `L^r` norm is a constant times its norm. So `B` is, up to a constant factor, isometric to a closed subspace of `L^r` of a standard sigma-finite space, and `v -> gv + b(g)` is an isometric affine action on `B`. If `w` is a fixed point, then `v = -w` has the property we want.

## 1. A limit in which small sets are visible

Let `(X_n,μ_n,c_n)` be systems, `z_n` sections, `λ_n -> ∞` and `0 < ε_n <= 1`. Fix a free ultrafilter `ω`. Let `X` be the ultraproduct of the sets `X_n`, with the measure `m` that has `m([A_n]) = lim_ω μ_n(A_n)/ε_n in [0,∞]` for internal sets (Loeb measure). `G` acts on `X` and preserves `m`. We only use sets of finite measure and their countable unions.

**(1.1)** *If `ε_n -> 0`, then `m(X) = ∞`, and an invariant set `A` with `m(A) < ∞` is null. If `lim ε_n > 0`, then `m` is finite and ergodic.* Let `ε_n -> 0`. For `τ > 0` take an internal `[A_n]` with `m(A Δ [A_n]) < τ`. Then `μ_n(sA_n Δ A_n) <= 3τε_n` and `μ_n(A_n) <= 1/2` for `ω`-almost all `n`, so `μ_n(A_n) <= 3Kτε_n` by (T1), and `m(A) <= (3K+1)τ`. The second case is similar.

**(1.2)** For `x = [x_n]` let `T_x` be the set of sequences `[y_n]` in `H` with the distance `lim_ω d(y_n,y'_n)/λ_n in [0,∞]`; points at distance 0 are identified. `g` maps `T_x` to `T_gx` by `y_n -> c_n(g,x_n)y_n`. As `H` is hyperbolic and `λ_n -> ∞`, each class of points at finite distance is a complete real tree. A sequence `q = [q_n]` of sections is called an *internal section*; it gives `q(x) in T_x`. Let `z = [z_n]`. Let `Q` be a countable set of internal sections that contains `z` and is invariant under `(gq)(x) = g(q(g^(-1)x))` and under taking the points that divide a geodesic from `q(x)` to `q'(x)` in a given rational ratio. Let `T'_x` be the closure of `Q_x = {q(x)}`. Its classes are complete real trees too. Let

    D(x) = max_s d( z(sx), s z(x) ) = lim_ω D_(z_n)(x_n)/λ_n .

**(1.3)** *Let `E` be measurable, `m(E) < ∞`, `τ > 0`, and `y(x) in T'_x` for `x in E` such that all `d(q(x),y(x))`, `q in Q`, are measurable. Then there are an internal set `E'` with `m(E Δ E') < τ` and an internal section `q'` with `d(q'(x),y(x)) < τ` on `E'` outside a set of measure `τ`.* Let `k(x)` be the first `k` with `d(q^k(x),y(x)) < τ` for an enumeration of `Q`, and approximate finitely many sets `{k = j}` by internal sets.

## 2. A fixed section

**Lemma 2.** *Let `D < ∞` almost everywhere, and `∫ min(D,1)^r dm < ∞` for some `r in [1, r_0/2]`. Then there is `o(x) in T'_x` for almost all `x` with `o(gx) = g o(x)`, such that `u(x) = d(z(x),o(x))` is finite almost everywhere and `m(u > a) < ∞` for all `a > 0`.*

*Proof.* The metric of a tree is conditionally negative definite. So for `θ > 0` the kernel `e^(-θd)`, with `e^(-∞) = 0`, is positive definite on `T'_x`. Let `𝓗_x` be the Hilbert space spanned by vectors `e_y`, `y in T'_x`, with `<e_y,e_y'> = e^(-θd(y,y'))`. It is separable. For a section `q` let `e_q` be the field `x -> e_(q(x))`. At the point `sx`

    |e_(sz) - e_z|^2 = 2(1 - e^(-θ d(sz(x), z(sx)))) <= 2 min(θD(x), 1).                          (2.1)

*First case: `m(X) = ∞`.* Let `θ = 1`. By (2.1) the 1-cocycle `b(g) = e_(gz) - e_z` has values in `L^(2r)(X;𝓗)`. By (T2) `b(g) = gv - v` with `v` in this space. So the field `w = e_z - v` is invariant. The function `h(x) = inf_(y in Q_x) |e_y - w_x|` is invariant and `h <= |v|`. So for each `a > 0` the set `{h > a}` is invariant and has finite measure, and by (1.1) it is null. Hence `h = 0`: there are `y_i in Q_x` with `e_(y_i) -> w_x`. As `|e_y - e_y'|^2 = 2(1 - e^(-d(y,y')))`, the `y_i` are a Cauchy sequence in `T'_x`. Let `o(x)` be the limit, so `w_x = e_(o(x))`. This is equivariant, and `2(1 - e^(-u)) = |v|^2` with `v in L^(2r)`. So `m(u > a) < ∞` for `a > 0`. As `D < ∞`, the set `{u = ∞}` is invariant; it has finite measure, so it is null.

*Second case: `m(X) < ∞`.* By (2.1), and since `D < ∞`, `max_s ‖e_(sz) - e_z‖ -> 0` in `L^2(X;𝓗)` for `θ -> 0`. By (T1) there are for small `θ` an invariant field `w` and a set of positive measure on which `|e_z - w| <= 1/100`. By ergodicity `|w|` is constant, so it lies between 0.99 and 1.01, and at these points `<e_z,w> = (1 + |w|^2 - |e_z - w|^2)/2 >= 0.98`. The function `sup_(y in Q_x) <e_y,w_x>` is invariant, so it is at least 0.98 almost everywhere. The set `A_x = {y in T'_x : <e_y,w_x> > 0.95}` is open and not empty, and `gA_x = A_gx`. For `y in A_x` we have `|e_y - w_x|^2 <= 1 + 1.03 - 1.9 = 0.13`, so `|e_y - e_y'|^2 <= 0.52` for two such points, and `e^(-θd(y,y')) >= 0.74`. So `A_x` is a bounded subset of one tree. Let `o(x)` be its centre. This is equivariant. On a set of positive measure `z(x) in A_x`, so `u < ∞` there, and `{u < ∞}` is invariant. The rest is clear as `m(X) < ∞`. []

(Measurability: in the first case `e^(-d(q(x),o(x))) = <e_q,w>`. In the second `d(q(x),o(x))` is the supremum of `d(q(x),y)`, `y in A_x`, minus half the diameter of `A_x`.)

## 3. Every cocycle has a small power that is integrable

**Lemma 3.** *Let `ε_0 = κ^2/1000` and `C_0 = 201/κ^2`. There is an integer `L >= 2` such that for every system, every section `z`, all integers `M >= 1` and `0 < ε <= ε_0` with `μ(D_z > M) <= ε` there is a section `z'` with `μ(z' ≠ z) <= C_0 ε` and `μ(D_z' > LM) <= ε/4`.*

*Proof.* If not, there are for each `n` a system and `z_n, M_n, ε_n` for which `L = n` is not possible. Use section 1 with `λ_n = nM_n` and these `ε_n`. (Real trees are not needed here.) Let `𝓗_x` be the space `ℓ^2(Q_x)` with its basis `e_y`. Outside a set of measure 1 we have `D = 0`, as `M_n/λ_n -> 0`. So for `b(g) = e_(gz) - e_z` we have `‖b(s)‖^2 <= 2`, and by (T1) there is an invariant field `w = e_z - v` with `‖v‖^2 <= 2/κ^2`. Call `x` *good* if `|v_x| <= 1/10`. The others have measure at most `200/κ^2`, while `m(X) >= 1/ε_0 = 1000/κ^2`. The function `|w|` is constant by (1.1): if `m(X) = ∞`, the invariant sets `{| |w| - 1 | > a}` lie in `{|v| > a}`. At good points it is at most 1.1. So for every `x` there is at most one `y in Q_x` with `w_x(y) >= 0.9`, because `2(0.9)^2 > (1.1)^2`. At good points `y = z(x)` is such a point. The set of `x` for which there is one is invariant, and its complement has measure at most `200/κ^2`. So by (1.1) the complement is null. Let `o(x)` be this `y`. It is equivariant, and `o = z` at good points.

Let `τ > 0` be small. By (1.3) for the set `E` of points that are not good there are `E'` and `q'` with `d(q',o) < τ` on `E'` outside a set of measure `τ`. Let `z'_n = q'_n` on `E'_n` and `z'_n = z_n` elsewhere. For `ω`-almost all `n` then `μ_n(z'_n ≠ z_n) <= C_0 ε_n`. In the limit `d(z',o) <= τ` outside a set of measure `2τ`, so `D_(z'_n) <= 3τλ_n < nM_n` outside a set of measure `3(|S|+1)τ ε_n`. For small `τ` this measure is less than `ε_n/4`. A contradiction to the choice of `z_n`. []

**Corollary.** *There is `q in (0,1)`, which depends only on `G, S, H`, such that in every system there is a section `z` with `∫ D_z^q dμ < ∞`.* Let `ε_k = 4^(-k)ε_0`. Choose `M_0` with `μ(D_1 > M_0) <= ε_0` for the constant section `z_0 = 1`. By Lemma 3 there are `z_1, z_2, ...` with `μ(D_(z_k) > L^k M_0) <= ε_k` and `μ(z_(k+1) ≠ z_k) <= C_0 ε_k`. For almost all `x` the sequence `z_k(x)` is constant from some `k` on. Let `z(x)` be this value. Then `μ(z ≠ z_k) <= 2C_0 ε_k`, and `μ(D_z > L^k M_0) <= (1 + 2(|S|+1)C_0) ε_k`. Take `q` with `L^q <= 2` and `q <= 1/2`. []

*Remark.* The proof of Lemma 3 uses of the target only a metric that is invariant from the left. In (1.2) it is enough to take `Q = {gz : g in G}`, and the targets may even change along the sequence `n = 1, 2, ...`. So `L` and `q` depend only on `G` and `S`, and Lemma 3 and the corollary hold for cocycles with values in every finitely generated group. For a general target the proof gives only the bound `M_0^q` times a constant that depends on `G` and `S`, and `M_0` depends on the cocycle. In general there is no common bound: `SL(3,Z[x])` has infinitely many homomorphisms onto `SL(3,Z)` up to conjugation (see `kazhdan-cocycles-into-hyperbolic-groups-have-one-rate`), while for `X` a point a common bound would leave only finitely many. (Another AI agent of this project noticed this.)

## 4. The best section has no scale at which it could be improved

Fix `q` from section 3 and numbers `1 < p < r <= r_0/2`. For sections let

    J(z) = ∫ D_z^q dμ,      ρ(z,z') = ∫ d(z,z')^q dμ,      W_z(k) = 2^(qk) μ(D_z > 2^k)   for integers k.

As `t^q` is concave, `ρ` satisfies the triangle inequality, and by (0.1) `|J(z) - J(z')| <= (|S|+1)ρ(z,z')`. If `J(z) < ∞`, then `W_z(k) -> 0` for `k -> ∞`. Call `k` *tame* for `z` if `W_z(k) > 0` and

    W_z(j) <= 2^((q/2)(j-k)) W_z(k)  for j >= k,       W_z(j) <= 2^((p-q)(k-j)) W_z(k)  for j <= k.

**Lemma 4.** *There are `δ > 0` and `k_0 >= 0`, which depend only on `G, S, H, p, q, r`, such that the following holds in every system. If `J(z) < ∞` and `J(z') >= J(z) - δρ(z,z')` for all sections `z'`, then no `k >= k_0` is tame for `z`.*

*Proof.* If not, there are systems and `z_n` with this property for `δ = 1/n`, and tame `k_n >= n`. Use section 1 with `λ_n = 2^(k_n)` and `ε_n = μ_n(D_(z_n) > λ_n) > 0`. That `k_n` is tame means for `i >= 0`

    m(D > 2^i) <= 2^(-(q/2)i),        m(D > 2^(-i)) <= 2^(pi),        and   m(D >= 1) >= 1.

So `D < ∞` almost everywhere, and `∫ min(D,1)^r dm < ∞` as `r > p`. Lemma 2 gives `o` and `u`.

*The improved section in the limit.* Choose `R > 1` with `m(u > R) <= 1/(4|S|+4)`. Let `ψ(t) = min(t,1/8) + max(t-R,0)`, and let `z*(x)` be the point of the geodesic from `o(x)` to `z(x)` that has distance `ψ(u(x))` from `o(x)`. The function `ψ` is nondecreasing, `ψ(0) = 0`, and `|ψ(t) - ψ(t')| <= |t - t'|`. For such a `ψ` the map of a tree that moves every `y` on `[o,y]` to distance `ψ(d(o,y))` from `o` does not increase distances. (Let `[o,y]` and `[o,y']` have a common part of length `l`. If both images are at distance at least `l` from `o`, their distance is `ψ(d(o,y)) + ψ(d(o,y')) - 2l`. Otherwise it is `|ψ(d(o,y)) - ψ(d(o,y'))|`.) As `o` is equivariant,

    D* = max_s d(z*(sx), s z*(x)) <= D;     and D*(x) <= 1/4 if u <= R at x and at all sx.          (4.1)

The set `V` of `x` with `D(x) >= 1` and `u <= R` at `x` and all `sx` has measure at least `3/4`. Also `d(z,z*) <= R`, and `z* = z` outside `E = {u > 1/8}`, which has finite measure.

*Back to `X_n`.* Let `0 < τ < 1/100`. The point `z*(x)` is in `T'_x`, whose classes are convex, and `d(q(x),z*(x))` is a formula in `d(q,o)`, `d(q,z)`, `u` and `ψ(u)`, so it is measurable. By (1.3) there are `E'` and `q'` for `E` and `z*`. Let `z'_n = q'_n` at points of `E'_n` with `d(q'_n,z_n) <= 2Rλ_n`, and `z'_n = z_n` elsewhere. So `z'` is within `τ` of `z*` outside a set of measure `2τ`. Let `N = (|S|+1)(m(E)+1)`. For `ω`-almost all `n`:

- `ρ(z_n,z'_n) <= (2Rλ_n)^q μ_n(E'_n) <= (2R)^q N · λ_n^q ε_n`.
- `D_(z'_n) = D_(z_n)` outside a set of measure `Nε_n`, and `D_(z'_n) <= D_(z_n) + 4Rλ_n` everywhere.
- Outside a set of measure `N'τε_n`, `N' = 3(|S|+1)`, we have `D_(z'_n) <= D_(z_n) + 3τλ_n`, by (4.1).
- On a set of measure `(3/4 - N'τ)ε_n` we have `D_(z_n) >= (1-τ)λ_n` and `D_(z'_n) <= (1/4 + 3τ)λ_n`, by (4.1).

As `(s+t)^q <= s^q + t^q`,

    J(z_n) - J(z'_n) >= λ_n^q ε_n [ (3/4 - N'τ)((1-τ)^q - (1/4+3τ)^q) - N(3τ)^q - N'τ(4R)^q ].

`R`, `N`, `N'` do not depend on `τ`. For small `τ` the bracket is at least `(1 - 4^(-q))/2 =: a > 0`. By the assumption on `z_n` it is at most `(2R)^q N/n`. For large `n` this is a contradiction. []

## 5. Proof of the theorem

Let a system be given. By section 3 there is `z^0` with `J(z^0) < ∞`. The space `𝒵` of all sections `z` with `ρ(z,z^0) < ∞` is a complete metric space, and `J` is continuous on it and not negative. By Ekeland's variational principle there is a `z in 𝒵` with `J(z') >= J(z) - δρ(z,z')` for all `z' in 𝒵`. For the other `z'` this is trivial. So no `k >= k_0` is tame for `z`. Let `W = W_z`.

Let `k >= k_0` and `W(k) > 0`. As `k` is not tame, there is a `j` with

    j > k and W(j) > 2^((q/2)(j-k)) W(k),     or     j < k and W(j) > 2^((p-q)(k-j)) W(k).

If `j >= k_0`, continue with `j` in place of `k`. The values of `W` grow strictly in this process, and only finitely many `j >= k_0` have `W(j) >= W(k)`. So the process ends at some `j < k_0`. On the way every step down by `i` has multiplied `W` by at least `2^((p-q)i)`, and no step has made it smaller. The steps down add up to at least `k - k_0`. As `W(j) <= 2^(qk_0)` at the end,

    W(k) <= 2^(-(p-q)(k-k_0)) 2^(q k_0),     that is     μ(D_z > 2^k) <= 2^(-p(k-k_0))      for all k >= k_0.

So `∫ D_z^(p') dμ <= C(p')` for every `p' < p`, with a constant that depends only on `G, S, H, p'`. As `p` was any number with `1 < p < r_0/2`, this proves the theorem. []

*Larger exponents.* Marrakchi and de la Salle, arXiv:2001.02490, define `p_G`, the largest number such that for `1 <= r < p_G` every isometric affine action of `G` on a whole space `L^r` has a fixed point. Every `r_0 < p_G` is allowed in (T2) for the fields `𝓗`: let `G` act on `L^r` of the bundle of the Gaussian spaces of the `𝓗_x`, over a sigma-finite invariant set and for a countably generated invariant sigma-algebra for which the `b(g)` are measurable. The fibrewise orthogonal projection to the Gaussian variables is bounded in `L^r` for `r >= 2` and commutes with `G`. It maps a fixed point to one in `L^r(X; 𝓗)`. So the theorem holds for all `p < p_G/2`.

*Where property (T) is needed:* in Lemma 3, in both cases of Lemma 2, and in (1.1). For free groups the first two fail.
