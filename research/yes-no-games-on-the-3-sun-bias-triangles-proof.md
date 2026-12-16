---
rg: 2
id: yes-no-games-on-the-3-sun-bias-triangles-proof
kind: route
title: Turn the three symmetries in free directions; the second derivative forbids opposite common parts, and what is left is full contact
target: yes-no-games-on-the-3-sun-and-bias-triangles
requires: [yes-no-games-on-the-3-sun-and-frustration, three-subspaces-dimensions-copied-in-two-cases]
---

`|x|^2 = τ(x*x)`. We write `A, B, C` for the symmetries of the middle questions. For the pair `(A, B)` let `r, s, s', b` be the coupling, the two outer couplings and the outer bias, `S = sA + s'B`, `c_AB = (AB + BA)/2`, `p = s^2 + s'^2`, `q = 2ss'`. So `S^2 = p + q c_AB`. In the same way for `(B, C)` and `(C, A)`. The best answers to the outer questions give the value

`Φ(A, B, C) = biases + Σ_pairs τ(r AB + |b + S|)`,   (1)

and `v_inf` is the largest value of `Φ` in tracial algebras.

## 1. Part 1

Suppose that `v_fin < v_inf` and `|b| ≥ |s| + |s'|` at one outer question. Then `|S| ≤ |b|`, so `|b + S| = |b| + sgn(b) S` for all symmetries `A, B`, with `sgn(0) = 1`. So `Φ` is the same as for the game in which this outer question has the couplings 0, and its two neighbours have the additional biases `sgn(b)s` and `sgn(b)s'`. This holds for matrices as well. So this game, too, has `v_fin < v_inf`. But its outer triangle is not frustrated, as `r · 0 · 0 = 0`. This contradicts part 1 of `yes-no-games-on-the-3-sun-and-frustration`.

## 2. Second derivatives

Let `v_fin < v_inf`, and let `A, B, C` be a best strategy that generates a factor `N`. If `N` were finite-dimensional, we would have `v_fin = v_inf`. So `N` is a II_1 factor. By part 2 of `yes-no-games-on-the-3-sun-and-frustration` the spectrum of `AB` lies in `{1, -1, e^{iθ}, e^{-iθ}}` with `(p + q cos θ)^{1/2} = |q/(2r)|`, and `rq < 0`.

*No pair commutes.* Suppose that `B` and `C` commute. By the same page the spectra of `AB` and `AC` have at most four points. Section 2 of the route `yes-no-games-on-the-3-sun-proof` shows that then the algebra grows at most quadratically and `v_fin = v_inf`; the argument there uses only these two facts. This is a contradiction. So for each pair the equation for `θ` has a solution in `(0, π)`, and `e^{iθ}` is in the spectrum.

**The function.** Let `h(c) = rc + max(|b|, (p + qc)^{1/2})` and `E(φ) = h(cos φ)`. By part 1 `|b| < |s| + |s'|`. We use two facts from the route `yes-no-games-on-the-3-sun-proof`: `c_AB` has no eigenvalue in `(-1, 1)` with `(p + qc)^{1/2} = |b|`, and there is no current, `h'(c_AB)[A, B] = 0`. So `(p + q cos θ)^{1/2} > |b|`, as `h' = r ≠ 0` where `(p + qc)^{1/2} < |b|`. Now `h_1(c) = rc + (p + qc)^{1/2}` is strictly concave with `h_1'(cos θ) = 0`. So

`E''(θ) = sin^2(θ) h_1''(cos θ) < 0`.

Let `σ` be the sign of `q`. At `c = σ` we have `(p + qc)^{1/2} = |s| + |s'| > |b|`. The angle with `cos φ = σ` is called the *long end*, the angle with `cos φ = -σ` the *short end*. At `cos φ = ±1`, `E'' = -(±1) h'(±1)`. By concavity `h_1'(1) < 0 < h_1'(-1)`. So

`E'' > 0` at the long end.

At the short end `(p + qc)^{1/2} = ||s| - |s'||`.

- If `|b| ≤ ||s| - |s'||` and `|s| ≠ |s'|`, then `h = h_1` everywhere, `h_1` is smooth on `[-1, 1]`, and `E'' > 0` at the short end.
- If `|b| > ||s| - |s'||`, then `h(c) = rc + |b|` near `c = -σ`, and `E'' = σr < 0` at the short end.
- The case `b = 0`, `|s| = |s'|` is left out in this section.

In all cases `E` is smooth near the angles of the spectrum of `AB`, and `E' = 0` there.

**The value near the best strategy.** Let `M_0 = N * L(Z)`, and let `H_a, H_b, H_c` be selfadjoint in `M_0`. Put `A_t = e^{itH_a}Ae^{-itH_a}`, and in the same way `B_t` and `C_t`. For small `t` the spectrum of `A_tB_t` is near that of `AB`. We claim that

`τ(|b + S_t|) = τ(max(|b|, |S_t|)) + a constant`   for small `t`.   (2)

Where `|S_t| ≥ |b|` and `S_t` is invertible, `|b + S_t| = |S_t| + b sgn(S_t)`. Where `|S_t| < |b|`, `|b + S_t| = |b| + sgn(b)S_t`. *First case, `|b| ≤ ||s| - |s'||` and `|s| ≠ |s'|`.* Then `S_t` is invertible with a fixed gap at 0, so `sgn(S_t)` is norm continuous in `t`, and its trace is constant. *Second case, `|b| > ||s| - |s'||`.* Let `χ_t` be the spectral projection of `c_{A_tB_t}` for a small neighbourhood of `-σ`. It commutes with `A_t` and `B_t` and is norm continuous. On `1 - χ_t`, `|S_t| > |b|` with a gap, and `τ(sgn(S_t)(1 - χ_t))` is constant as before. (For `b = 0` this term does not matter.) On `χ_t` we need `τ(S_tχ_t) = sτ(A_tχ_t) + s'τ(B_tχ_t)`. The projections `(1 + A_t)χ_t/2` and `(1 + B_t)χ_t/2` are norm continuous in `t`, so their traces are constant. This proves (2).

As `τ(A_t) = τ(A)` and so on, for small `t`

`Φ(A_t, B_t, C_t) = constant + τ(E(A_tB_t)) + the same for the other two pairs`,

where `E` of a unitary is meant as a function of the angle. This is largest at `t = 0`. So the second derivative at 0 is `≤ 0`.

**The second derivative.** Let `U = AB` and `D = H_b - H_a`. The pair `(A_t, B_t)` is conjugate to `(A, V_tBV_t*)` with `V_t = e^{-itH_a}e^{itH_b} = exp(itD + O(t^2))`. As `BV_tB = exp(itBDB + O(t^2))`,

`AV_tBV_t* = U (BV_tB)V_t* = U exp(itL + O(t^2))`,  `L = BDB - D`.

Let `P_i` be the spectral projections of `U` for its at most four eigenangles `α_i`. By the computation in the proof of Lemma 3 of `yes-no-games-on-the-3-sun-proof`, with `E'(α_i) = 0` for all `i`,

`d^2/dt^2 τ(E(A_tB_t)) = Σ_i E''(α_i) |P_iLP_i|^2`   at `t = 0`.

The term `O(t^2)` in the exponent contributes a multiple of `τ(E'(U) ·) = 0`.

Let `P^{++}` be the projection onto `{A = 1, B = 1}`, and `P^{+-}, P^{-+}, P^{--}` in the same way. For the angle 0 we have `P_i = P^{++} + P^{--}`, and `B = ±1` on the two parts, so `P_iLP_i = -2(P^{++}DP^{--} + P^{--}DP^{++})`. For the angle `π` we get `-2(P^{+-}DP^{-+} + P^{-+}DP^{+-})`. Let `P_+` and `P_-` be the projections for `θ` and `-θ`. As `BUB = U*`, `BP_+B = P_-`, and as `BLB = -L`, `P_-LP_- = -B(P_+LP_+)B`. So the contribution of the pair is

`4E''(0)(|P^{++}DP^{--}|^2 + |P^{--}DP^{++}|^2) + 4E''(π)(|P^{+-}DP^{-+}|^2 + |P^{-+}DP^{+-}|^2) + 2E''(θ)|P_+LP_+|^2`.   (3)

The sum of (3) over the three pairs, with `D = H_b - H_a`, `H_c - H_b`, `H_a - H_c`, is `≤ 0`. By continuity this holds for selfadjoint `H_a, H_b, H_c` in `L^2(M_0)`. It also holds for all `H_a, H_b, H_c` in `L^2(M_0)`, because the value of (3) at `H + iH'` with selfadjoint `H, H'` is the sum of the values at `H` and `H'`.

## 3. All components can be prescribed

Let `𝓗` be the closure of `NgN` in `L^2(M_0)`, where `g` is the generator of `Z`. As a bimodule over `N` it is the space of Hilbert-Schmidt operators on `L^2(N)`. Let `Ψ` be the map that sends `(H_a, H_b, H_c)` in `𝓗^3` to the 15 components

`P^{++}DP^{--}, P^{--}DP^{++}, P^{+-}DP^{-+}, P^{-+}DP^{+-}, P_+LP_+`  for each of the three pairs,

in the sum of the spaces `P^{++}𝓗P^{--}, ..., P_+𝓗P_+`.

**Lemma.** *`Ψ` has dense range.*

*Proof.* Let a vector be orthogonal to the range. Let `x_1, x_2, x_3, x_4, y` be its components for the pair `(A, B)`, and let `W_AB = x_1 + x_2 + x_3 + x_4 + (ByB - y)`. Then the inner product of the components of `(H_a, H_b, H_c)` for this pair with `(x_1, ..., y)` is `⟨D, W_AB⟩`. So for all `H_a, H_b, H_c` in `𝓗`

`⟨H_b - H_a, W_AB⟩ + ⟨H_c - H_b, W_BC⟩ + ⟨H_a - H_c, W_CA⟩ = 0`.

Hence `W_AB = W_BC = W_CA`. Call this `W`. It anticommutes with `A` and `B`: for `x_1 = P^{++}x_1P^{--}` we have `Ax_1 = x_1 = -x_1A` and `Bx_1 = x_1 = -x_1B`, and similarly for `x_2, x_3, x_4`. As `y = P_+yP_+`, `y` commutes with `U = AB`, so `ByB = AyA`; and `B(ByB - y) = yB - By = -(ByB - y)B`, and the same with `A`. In the same way `W` anticommutes with `C`. So the operator `W*W` on `L^2(N)` commutes with `A, B, C`, hence with `N`. It is of trace class. If `W ≠ 0`, a spectral projection of `W*W` gives a nonzero finite-dimensional subspace of `L^2(N)` that is invariant under the II_1 factor `N`. There is none. So `W = 0`. Then `x_1 = P^{++}WP^{--} = 0`, since `ByB` lies in `P_-𝓗P_-` and `P^{++}, P^{--}` are orthogonal to `P_+, P_-`. In the same way `x_2 = x_3 = x_4 = 0`, and `y = -P_+WP_+ = 0`. The same holds for the other pairs. ∎

**Proof of part 3.** Suppose that for the pair `(A, B)` `E'' > 0` at the angle 0 and `P^{++} ≠ 0 ≠ P^{--}`. Then `P^{++}𝓗P^{--} ≠ 0`. By the lemma there are `H_a, H_b, H_c` for which the component `P^{++}DP^{--}` is as close as we like to a fixed `x ≠ 0`, and the other 14 components are as close as we like to 0. Then the sum of (3) over the pairs is close to `4E''(0)|x|^2 > 0`. This is a contradiction. The same argument works for the angle `π` with `P^{+-}` and `P^{-+}`, and for the other pairs. So at each end with `E'' > 0` one of the two spaces is 0. By section 2 this gives part 3 for games in which the case `b = 0`, `|s| = |s'|` does not occur at any outer question.

If this case occurs at the pair `(A, B)`, then at the short end `(p + qc)^{1/2} = |s||A + σB|` is not smooth. We use a smaller function there. Let `F` be equal to `E` near the other angles of the spectrum of `AB`, and `F(φ) = r cos φ` near the short end `φ_0`. As `|S| ≥ 0`, `F ≤ E`, with equality on the spectrum of `AB`. So for small `t` `Φ` is at least the expression with `F` in place of `E`, with equality at `t = 0`. Hence this expression, too, is largest at `t = 0`, and its second derivative is `≤ 0`. Here `F' = 0` on the spectrum and `F''(φ_0) = σr < 0`, so this pair behaves like one with `|b| > ||s| - |s'||`. (The trace in (2) causes no difficulty, since `b = 0`.) So part 3 holds in general. ∎

## 4. Part 2

Suppose that `v_fin < v_inf` and no outer question has a triangle. By part 1, `|b| ≤ ||s| - |s'||` at each outer question. If `b = 0` and `|s| = |s'|` at some outer question, we change `s` a little. As `v_fin` and `v_inf` are continuous, `v_fin < v_inf` still holds, and still `|b| ≤ ||s| - |s'||`. So let `|s| ≠ |s'|` at each outer question.

Take a best strategy `A, B, C` that generates a factor. By part 3, for each pair

`P^{++} = 0 or P^{--} = 0`,  and  `P^{+-} = 0 or P^{-+} = 0`.   (4)

Replacing `A` by `-A` and changing the signs of the bias and the couplings of this question changes neither `v_fin` and `v_inf`, nor the assumptions, nor (4). So we may assume that `τ(A), τ(B), τ(C) ≤ 0`. Let `p, q, r` now be the spectral projections of `A, B, C` for the eigenvalue 1, in the order for which `τ(p) ≤ τ(q) ≤ τ(r) ≤ 1/2`. For two of them, say `p` and `q`,

`τ(P^{--}) - τ(P^{++}) = 1 - τ(p) - τ(q) ≥ 0`,  `τ(P^{-+}) - τ(P^{+-}) = τ(q) - τ(p) ≥ 0`.

(The part of the pair with the angle `θ` contributes the same to `p`, `q`, `1 - p` and `1 - q`.) With (4), `P^{++} = 0` and `P^{+-} = 0`. So `p` lies in the part with the angle `θ`. There `(AB + BA)/2 = cos θ`, which gives `pqp = ((1 + cos θ)/2)p = cos^2(θ/2)p`. In the same way `prp = cos^2(θ'/2)p` and `qrq = cos^2(θ''/2)q` with the angles `θ', θ''` of the other two pairs.

By part 2 of `three-subspaces-dimensions-copied-in-two-cases` there are projections in `R^ω` with the same equations and the same traces. These determine the joint law of each pair, and `Φ` depends only on these laws. So `Φ` takes the value `v_inf` in `R^ω`. The three symmetries lift to sequences of symmetries in matrix algebras, and `Φ` is continuous along them. So `v_fin = v_inf`. This is a contradiction. ∎

**The consequence.** If `b_ij = 0` for all outer questions, no outer question has a triangle. So `v_fin = v_inf` by part 2.
