---
rg: 2
id: bridges-on-infinite-networks-work-as-traps-proof
kind: route
title: Join the stations like the vertices of the 3-regular tree and give each its own place of E; a function with small energy is then small on E, and the gaps of the line can be treated one by one
target: bridges-on-infinite-networks-work-as-traps
requires: []
---

We use the notation of the statement. All functions are real and finitely supported; for complex functions treat real and imaginary part separately. `E_B(f)` is the sum of `|f(x) − f(y)|²` over all bridges `{x, y}`, so `E_{G+B} = E_G + E_B`.

We use two known facts. (K) On the 3-regular tree `𝕋` the adjacency operator has norm `2√2`. So `Σ |g(q) − g(q′)|² ≥ (3 − 2√2) Σ g(q)²`, where the first sum is over the edges of `𝕋`. (R) Let `K` be a connected infinite 4-regular graph, where loops and multiple edges are allowed and a loop counts twice for the degree. Then the supremum of the spectrum of its adjacency operator `A_K` is at least `2√3`. (The number of closed walks of length `n` at a vertex is at least that in the 4-regular tree, which covers `K`; here a loop can be walked in two directions. So the norm of `A_K` is at least `2√3`. Since all entries of `A_K` are nonnegative, its norm is the supremum of its spectrum.)

The remark on the norm of the walk: the walk is `1 − Δ/N` with the Laplace operator `Δ` of `G + B`, for which `⟨Δf, f⟩ = E_{G+B}(f)` and `0 ≤ Δ ≤ 2D + 2`. For `N ≥ 2D + 2` it is positive, and its norm is `1 − λ/N`. On the line with `N = 4` its spectrum lies in `[−1/2, 1 − λ/4]`, since `Δ ≤ 6`. And `λ ≤ 2`, so that `1 − λ/4 ≥ 1/2`: if a place `v` has no bridge, then `E(δ_v) = 2`; if every place has a bridge, take a bridge `{x, y}` and `f = δ_x + δ_y`, which has at most 4 edges to the outside and `‖f‖² = 2`.

## 1. The bridges

If all ends of `B` lie in `E′` and `f` vanishes on `E′`, then `E_{G+B}(f) = E_G(f)`. This proves the first claim of part 1.

Now let `E` and the stations be given. Both are countably infinite. Number the stations by the vertices `q` of the 3-regular tree `𝕋`, and let the station `q` be the path `a_q, b_q, c_q, d_q`. Color the edges of `𝕋` with the colors `a, b, c` such that each vertex has one edge of each color. Choose a bijection `q ↦ e_q` from the stations to `E`. The bridges are

- `{a_q, a_{q′}}`, `{b_q, b_{q′}}` or `{c_q, c_{q′}}` for each edge `{q, q′}` of `𝕋`, according to its color,
- `{d_q, e_q}` for each `q`.

So each place of `E` and of the stations has exactly one bridge.

**Lemma 1.** *Let `E_S(f)` be the sum of `|f(v) − f(w)|²` over the edges `a_qb_q`, `b_qc_q`, `c_qd_q` of all stations. Then*

`Σ_{e ∈ E} f(e)² ≤ 41 (E_S(f) + E_B(f)) ≤ 41 E_{G+B}(f)`.

*Proof.* Let `g(q) = f(b_q)`. For an edge `{q, q′}` of color `a`

`|g(q) − g(q′)|² ≤ 3 ( |f(b_q) − f(a_q)|² + |f(a_q) − f(a_{q′})|² + |f(a_{q′}) − f(b_{q′})|² )`,

and in the same way for color `c`. For color `b` the two sides `|g(q) − g(q′)|²` and `|f(b_q) − f(b_{q′})|²` are equal. In the sum over all edges of `𝕋` each edge of a station and each bridge occurs at most once on the right. So by (K)

`Σ_q f(b_q)² ≤ 3/(3 − 2√2) · (E_S(f) + E_B(f)) ≤ 17.5 (E_S(f) + E_B(f))`.

Finally `e_q` is joined to `b_q` by the way `b_q, c_q, d_q, e_q` with three steps, so `f(e_q)² ≤ 2 f(b_q)² + 6 ( |f(b_q) − f(c_q)|² + |f(c_q) − f(d_q)|² + |f(d_q) − f(e_q)|² )`. The sum over `q` is at most `(35 + 6)(E_S(f) + E_B(f))`. ∎

*Second claim of part 1.* We may assume `λ₀ = λ₀(E) > 0`. There is a vertex `v ∉ E`, and `E_G(δ_v) ≤ D`, so `λ₀ ≤ D`. Let `f` be given, and let `g = f` outside `E` and `g = 0` on `E`. For an edge between `v ∉ E` and `w ∈ E` we have `|g(v) − g(w)|² = f(v)² ≤ 2|f(v) − f(w)|² + 2f(w)²`. So `E_G(g) ≤ 2E_G(f) + 2D Σ_E f²`. With Lemma 1

`‖f‖² = ‖g‖² + Σ_E f² ≤ (1/λ₀)(2E_G(f) + 2D Σ_E f²) + Σ_E f² ≤ (1/λ₀)(2 + 3D · 41) E_{G+B}(f) ≤ (125 D/λ₀) E_{G+B}(f)`,

where we used `1 ≤ D/λ₀` and `D ≥ 1`. ∎

## 2. The bound for the line

Let the places `s + 1, …, s + m − 1` have no bridge. Let `f(s + i) = sin(πi/m)` for `0 ≤ i ≤ m` and `f = 0` elsewhere. Then `f` vanishes at all ends of bridges, so `E_B(f) = 0`, and at the places `s + i` with `0 < i < m` we have `2f(s + i) − f(s + i − 1) − f(s + i + 1) = (2 − 2 cos(π/m)) f(s + i)`. Hence `E_ℤ(f) = (2 − 2 cos(π/m)) ‖f‖²`. So `h ≤ π/m`.

If among each `m − 1` consecutive places there is an end of a bridge, then the lower density of the ends is at least `1/(m − 1) > 1/m`. This proves part 2. ∎

## 3. The line with stations

Let `λ_m = 2 − 2 cos(π/m) = 4 sin²(π/(2m))`. So `λ_m ≤ π²/m²`. Let `B` be as in Section 1 for `E = mℤ`, and let `f` be given. Consider the interval from `s = jm` to `s + m`, and put `α = f(s)`, `β = f(s + m)`. Let `ℓ` be the linear function on it with the same values `α`, `β` at the ends, and `g = f − ℓ`. Let `E_j` denote the energy on the `m` edges of the interval. Since `g` vanishes at the ends and `ℓ` has constant differences, `E_j(f) = E_j(g) + E_j(ℓ) ≥ E_j(g)`. And `Σ g² ≤ E_j(g)/λ_m`, since `λ_m` is the smallest eigenvalue for functions on the interval that vanish at both ends. For `η > 0`

`Σ_{v = s}^{s+m−1} f(v)² ≤ (1 + η) Σ g² + (1 + 1/η) Σ_{v=s}^{s+m−1} ℓ(v)² ≤ (1 + η) E_j(f)/λ_m + (1 + 1/η) m (α² + β²)`.

Sum over all `j`. Each multiple of `m` belongs to two intervals. With Lemma 1

`‖f‖² ≤ (1 + η) E_ℤ(f)/λ_m + 2(1 + 1/η) m Σ_E f² ≤ [ (1 + η)/λ_m + 82 (1 + 1/η) m ] E_{ℤ+B}(f)`.

Hence `λ_m/λ(ℤ + B) ≤ 1 + η + 82 (1 + 1/η) m λ_m ≤ 1 + η + 82π² (1 + 1/η)/m`. With `t = √(82π²/m)` and `η = t` the right side is `1 + 2t + t² = (1 + t)²`, and `t ≤ 29/√m`. This proves the inequality in part 3.

For the angle, `2 − 2 cos h = 4 sin²(h/2) ≤ h²`, so `m h ≥ m √λ_m/(1 + 29/√m)`, and `m √λ_m = 2m sin(π/(2m)) → π`. ∎

## 4. The line without stations

Let `B` be a perfect matching of `mℤ`, and let `h = π/(6m)`, `λ = 2 − 2 cos h`. Let `K` be the graph whose vertices are the bridges and whose edges are the intervals `[jm, (j+1)m]`; such an edge joins the bridge at `jm` with the bridge at `(j+1)m`. It is connected, infinite and 4-regular, where an interval between the two ends of one bridge gives a loop.

Let `g` be a finitely supported function on the vertices of `K`. Define `f` on `ℤ`: at both ends of a bridge `p` let `f = g(p)`; and on an interval from an end of `p` to an end of `q`, at distance `i` from the first,

`f = ( g(p) sin(h(m − i)) + g(q) sin(hi) ) / sin(hm)`.

Then `E_B(f) = 0`. Inside the interval `2f(i) − f(i−1) − f(i+1) = λf(i)`. By summation by parts the energy on the interval, minus `λ` times the sum of `f(i)²` over `0 < i < m`, is

`f(0)(f(0) − f(1)) + f(m)(f(m) − f(m − 1))`.

Here `f(0) − f(1) = g(p) − ( g(p) sin(hm − h) + g(q) sin h )/sin(hm) = (1 − cos h) g(p) + (sin h/sin(hm)) ( cos(hm) g(p) − g(q) )`, and `f(m) − f(m−1)` is the same with `p` and `q` exchanged. Sum over all intervals. Each vertex `p` of `K` occurs as an end of an interval four times, and `4(1 − cos h) g(p)² = λ · 2g(p)²` is `λ` times the sum of `f²` over the two ends of the bridge `p`. So

`E_{ℤ+B}(f) − λ‖f‖² = (sin h/sin(hm)) ( 4 cos(hm) ‖g‖² − ⟨A_K g, g⟩ )`.

Now `4 cos(hm) = 4 cos(π/6) = 2√3`. By (R), for each `ε > 0` there is `g ≠ 0` with `⟨A_K g, g⟩ ≥ (2√3 − ε)‖g‖²`. Then `E_{ℤ+B}(f) − λ‖f‖² ≤ ε (sin h/sin(hm)) ‖g‖² ≤ ε‖f‖²`, since `sin h ≤ sin(hm)` and `‖f‖² ≥ 2‖g‖²`. So `λ(ℤ + B) ≤ λ`, and the angle of `ℤ + B` is at most `π/(6m)`. ∎
