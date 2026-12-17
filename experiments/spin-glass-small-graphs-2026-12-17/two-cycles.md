# The flip inequality for graphs with at most two independent cycles

*Derived by an AI agent on 17 December 2026. Every identity and inequality below was checked with fractions at 3,000 random points (`two_cycles_check.py`). Not yet read by anybody else. Not searched for in the literature.*

**Setting.** A finite graph, a strength `u_e` in `[0,1)` for every bond, independent fair signs `x_e = ±u_e`. `Ẑ(x)` is the sum over even subgraphs `C` of `∏_{e in C} x_e`, `N(x)` the same over subgraphs with odd degree exactly at two marked points `0` and `z`, `g = N/Ẑ = ⟨s_0 s_z⟩`. For a set `h` of bonds, `Ẑ_h` is `Ẑ` after the signs in `h` are reversed.

**Theorem.** If the graph has at most two independent cycles, then `E g² Ẑ_h² ≤ E g² Ẑ²` for every `h`. Hence `E g² ≤ E N² / E Ẑ²`: the glass is weaker than the ferromagnet with `tanh K_e = u_e²`.

This contains the square with a diagonal whose ends are not marked, the smallest graph that is not series-parallel between its two marked points.

## 1. A walk instead of a graph

Let `r` be the number of independent cycles, `C_1, …, C_r` a basis of them, and `Γ` a path from `0` to `z`. Give each bond the vector `v_e` in `V = (Z/2)^r` whose `i`-th entry says whether `e` lies in `C_i`, and the sign `ε_e = −1` if `e` lies in `Γ`, otherwise `+1`. On `V` put

    ν = the convolution over all e of  (1+u_e)/2 δ_0 + (1−u_e)/2 δ_{v_e},
    M = the convolution over all e of  (1+u_e)/2 δ_0 + ε_e (1−u_e)/2 δ_{v_e}.

A character of `V` belongs to an even subgraph `C`. The transform of `ν` there is `∏_{e in C} u_e`, that of `M` is `∏ u_e` over the symmetric difference of `C` and `Γ`. So, up to one constant factor for both, `ν(w)` and `M(w)` are `Ẑ` and `N` for the sign patterns that belong to `w`, up to a common sign of `N`, and every `w` comes from equally many patterns. The theorem says

    W_h = Σ_w M(w)² (1 − ν(w+h)²/ν(w)²) ≥ 0     for every h in V.      (*)

Steps with the same `v` and the same `ε` combine into one: their strengths multiply. A step with `v = 0` changes nothing or multiplies `M` by `u`.

## 2. One cycle

`V = {0, h}`, strengths `p` for `(h,+)` and `q` for `(h,−)`. Up to a constant `ν = 1 ± pq`, `M = q ± p`, and `W_h = 16 p² q² (1−p²)(1−q²)/(1−p²q²)² ≥ 0`.

## 3. Two cycles: the formula

`V = {0, v_1, v_2, v_3}`. Let `p_i` be the strength of `(v_i,+)`, `q_i` that of `(v_i,−)`, all in `[0,1]` (1 if there is no such step), and `n_i = p_i q_i`. By symmetry let `h = v_1`. Put, for the two signs `±`,

    P = 1 ± n_2n_3,   Q = n_3 ± n_2,   a = q_2q_3 ± p_2p_3,   b = q_2p_3 ± q_3p_2,   x = p_1²,   y = q_1².

The pair `{0, v_1}` belongs to `+` and the pair `{v_2, v_3}` to `−`. Up to a constant factor `ν = P ± n_1Q` and `M = q_1a ± p_1b` on such a pair, and

    W_h = 16 n_1² S(x,y),    S(x,y) = Σ_± P Q (aP − x bQ)(bP − y aQ) / (P² − xy Q²)².

It remains to show `S ≥ 0` for `x, y` in `[0,1]`.

## 4. It is enough to take x = 1

Write the product in the numerator as `PQ ab (P² + xy Q²) − x P²Q² b² − y P²Q² a²`. Fix `xy`. Then `S = c_0 − c_1 x − c_2 y` with `c_1, c_2 ≥ 0`. On the curve where `xy` is fixed, `c_1x + c_2y` is convex as a function of `x`, so `S` is smallest at an end: `x = 1` or `y = 1`. Exchanging `p_3` and `q_3` exchanges `a` with `b` and `x` with `y` and leaves `P` and `Q` alone. So let `x = 1`.

## 5. What makes it work

    P² − Q² = (1 − n_2²)(1 − n_3²) =: K     has the same value for both signs.

Put `L = aP − bQ` and `R = bP − aQ`. Multiplying out gives

    L = q_2q_3 (1−p_2²)(1−p_3²) ± p_2p_3 (1−q_2²)(1−q_3²),
    R = q_2p_3 (1−p_2²)(1−q_3²) ± p_2q_3 (1−q_2²)(1−p_3²),      K b = P R + Q L.

So `P, Q, a, b, L, R, aP, bP` all have the form `e ± o` with `e, o ≥ 0`. Below `P'` is `P` with the other sign, and `m = n_2n_3`, so `P P' = 1 − m²`.

**Lemma.** Let `e_i, o_i ≥ 0`, `0 ≤ κ ≤ 1`, and suppose `o_1 ≥ κe_1` and `e_1 ≥ κo_1`. Then `Σ_± (1 ∓ κ)(e_1 ± o_1)(e_2 ± o_2)(e_3 ± o_3) ≥ 0`.
*Proof.* With `X = e_2e_3 + o_2o_3` and `Y = e_2o_3 + o_2e_3` the sum is `2[X(e_1 − κo_1) + Y(o_1 − κe_1)]`. ∎

It applies to the factor `Q = n_3 ± n_2` for every `κ ≤ m = n_2n_3`.

## 6. The sum at x = 1

As `P² − yQ² = (1−y)P² + yK` and `bP − yaQ = (1−y)bP + yR`, the sum `S(1,y)`, multiplied by the square of the product of the two values of `P² − yQ²`, is

    Σ_± [(1−y)P'² + yK]² · P Q L · [(1−y) bP + yR]
      = (1−y)³ (i) + (1−y)² y (ii) + (1−y) y² [2K (iii) + K² (iv)] + y³ K² (v),

    (i)   = Σ P'⁴ P² Q b L,        (ii)  = Σ (P'⁴ P Q L R + 2K P'² P² Q b L),
    (iii) = Σ P'² P Q L R,         (iv)  = Σ P² Q b L,         (v) = Σ P Q L R.

Each of the five is at least 0.

* **(iv), (v)** are sums over both signs of products of terms `e ± o`. Only products with an even number of `o` survive, with factor 2.
* **(iii)** is `P P' Σ P' Q L R`, and `P' = 1 ∓ m`: the lemma with `κ = m`.
* **(ii)**: put `K b = P R + Q L` into the second part. Then (ii) `= P P' ( Σ [P'³ + 2 P P'·P] Q L R + 2 P P' Σ Q² L² )`. Here `P'³ + 2PP'·P = (3 + m²) ∓ m(1 + 3m²)`, and `m(1+3m²)/(3+m²) ≤ m`: the lemma again. The second sum is a sum of squares.
* **(i)** is `(P P')² Σ P'² Q b L`. With `s = p_2² + p_3²`, `t = q_2² + q_3²`, `σ = p_2²p_3²`, `τ = q_2²q_3²` one has `Q b = q_2q_3 s ± p_2p_3 t`, and

      Σ P'² Q b L = 2 τ (1−p_2²)(1−p_3²) [(1+στ)s − 2σt] + 2 σ (1−q_2²)(1−q_3²) [(1+στ)t − 2τs].

  Since `t ≤ 1 + τ` and `s ≥ 2√σ`, the first bracket is at least `2√σ (1 − √σ)(1 − √σ τ) ≥ 0`. The second is the same with `p` and `q` exchanged. ∎

## What is open

`(*)` for `r ≥ 3`. It is exact for all six bonds on 4 points (`r = 3`, `peredge.c`). For general steps, without any graph, a short search with rounding (`walk.c`: all `2(2^r − 1)` steps, 400 climbs each for `r = 1, 2, 3` and 40 for `r = 4`) found no violation. So a proof should not need the graph. For `r ≥ 3` there is no single constant `K` for all pairs, and that is where this proof stops.
