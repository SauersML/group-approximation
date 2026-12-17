# Bordisms with cut points and bordisms with intervals give equivalent presheaves

State: 17 December 2026. Proof on paper, not formalised in Lean. Checked line by line by a second reader (an AI agent, like the author) who wrote the Lean definition `Cell` but worked on
neither the plan nor the proof. The plan with triples (cut points and intervals together), the pullback along bounded embeddings and the convexity
argument were proposed by another AI reader; Calaque and Scheimbauer (arXiv:1509.08906, section 6.2.3)
sketch a version with cut points, state that it is equivalent to the one with intervals, and leave the details to the reader.

## 0. The four presheaves

Fix n, a multi-index k = (k_i), 0 ≤ i < n, and a number of parts m. Let X be a smooth manifold without boundary (the parameters). Write points of the ambient space as (v, p, x) with v in ℝ^N, p in ℝ^n,
x in X, and p_{≥i} = (p_i, ..., p_{n-1}). A *family over* an open set B ⊂ ℝ^n × X is a subset M ⊂ ℝ^N × B that is a smooth submanifold, submersive over X with n-dimensional fibres, proper over B, with a framing
of the vertical tangent bundle and a decomposition into m open and closed parts. Let `Sing_i(M)` be the set of points of M at which p_{≥i}, restricted to the vertical tangent space, is not
surjective. It is closed in M.

- **C(X)** (cut points): a family M over ℝ^n × X and smooth functions t^i_0 ≤ ... ≤ t^i_{k_i} on X, such that p_i ≠ t^i_j(x) on Sing_i(M).
- **T(X)** (both): (M, t) in C(X) and smooth functions a^i_j < t^i_j < b^i_j with a^i_j ≤ a^i_{j+1}, b^i_j ≤ b^i_{j+1}, such that p_i is not in [a^i_j(x), b^i_j(x)] on Sing_i(M).
- **J(X)** (intervals, manifold over ℝ^n): the same as T(X) without t, with a^i_j < b^i_j.
- **I(X)** (intervals, manifold over the box): functions a, b as in J(X); B = {(p,x) : a^i_0(x) < p_i < b^i_{k_i}(x) for all i}; a family M over B; and p_i is not in [a^i_j(x), b^i_j(x)] on Sing_i(M).

So in I the j-th interval is [a_j, b_j] cut with the box; the outer ones are half open. In C the condition is the field `transverse` of the Lean structure `Cell`. For X = the affine simplex, and N → ∞, C is `Bord n`.

A map of multi-indices picks out or repeats cut points and intervals, and in I it restricts M to the smaller box; a map of finite pointed sets relabels or drops parts; a smooth map X' → X pulls everything back. The maps

    C  ←  T  →  J  →  I        (forget a, b;  forget t;  restrict M to the box)          (1)

commute with all of these on the nose.

**Theorem.** For every multi-index and every m the three maps in (1) are weak equivalences of simplicial sets l ↦ (value on the affine l-simplex). So they are levelwise weak equivalences of simplicial presheaves on
Γ × Δ^n, and maps into an injectively fibrant presheaf do not distinguish the version with cut points from the version with intervals.

Because the maps in (1) are natural, nothing has to be checked about faces and degeneracies: one multi-index at a time is enough.

**Criterion used** (Madsen-Weiss, *The stable moduli space of Riemann surfaces: Mumford's conjecture*, the relative surjectivity criterion, Proposition 2.4.4 in arXiv:math/0212321v3). Let E → F be a map of sheaves on
smooth manifolds. Suppose that for every X, every closed A ⊂ X, every y in F(X) and every lift s of y over a neighbourhood of A there is an element e of E(X) that agrees with s near A, and an element of F(X × ℝ) that is y on a neighbourhood of τ ≤ 0, the
image of e on a neighbourhood of τ ≥ 1, and constant in τ near A (a *concordance* relative to A). Then E → F is a weak equivalence on affine simplices.
For fixed N the four presheaves are sheaves on X: properness over B, smoothness and all conditions are local in X. Weak equivalences pass to the union over N.

## 1. One formula

For m in ℝ, r > 0, σ in [0,1] put

    e(p) = e_{σ,m,r}(p) = m + (p - m) / sqrt(1 + σ (p - m)^2 / r^2).

It is smooth in (σ, m, r, p), with positive derivative in p. For σ = 0 it is the identity. For σ > 0 its image is the interval |q - m| < r/√σ, which contains |q - m| < r and is equal to it for σ = 1. The inverse is
q ↦ m + (q - m)/sqrt(1 - σ (q - m)^2/r^2), smooth in all variables where it is defined.

Let e_x = ∏_i e^i_x be a product of such maps, with σ, m, r smooth functions of x. For a family M over B let e^*M = {(v,p,x) : (v, e_x(p), x) in M}, a family over {(p,x) : (e_x(p), x) in B}. Properness: a compact set of
(p,x) has a compact image. The framing is transported by the derivative. As e_x is a product, the functions p_{≥i} on e^*M and on M differ by a diffeomorphism onto an open set, so

    (v, p, x) in Sing_i(e^*M)   if and only if   (v, e_x(p), x) in Sing_i(M).          (2)

So cut points and closed intervals in the image of e^i_x can be transported by the inverse of e^i_x, and all conditions are kept. Cut points need not be fixed; they may move and coincide.

**In the next two sections:** A ⊂ X is closed, the lift is given over the open set U ⊃ A. Choose open sets A ⊂ W, closure(W) ⊂ V, closure(V) ⊂ U, a smooth λ : X → [0,1] with λ = 0 on W and λ = 1 outside V, and a smooth θ : ℝ → [0,1]
with θ = 0 for τ ≤ 1/4 and θ = 1 for τ ≥ 3/4. So what is said below for τ ≤ 0 and for τ ≥ 1 holds on neighbourhoods of these sets, as the criterion asks.

## 2. T → J

Let (M, a, b) in J(X), and let t be given over U. The midpoints s_j = (a_j + b_j)/2 satisfy a_j < s_j < b_j and s_j ≤ s_{j+1}, and these conditions on (t_j) are convex. So (1-λ) t + λ s, read as s outside V, is a lift over all of X
that agrees with t on W. No concordance is needed. ∎

## 3. T → C

Let (M, t) in C(X), and let intervals (a, b) be given over U. For each direction i choose a smooth function c^i > 0 on X with c^i > |t^i_j| everywhere and c^i > |a^i_j|, |b^i_j| on closure(V). Let e_σ be the product of the maps
of section 1 with m = 0 and r = 2c^i.

*Concordance.* Over X × ℝ take σ = λ(x)θ(τ), the manifold e_σ^*M and the cut points e_σ^{-1}(t). They are defined, since |t^i_j| < c^i < r. By (2) this is an element of C(X × ℝ). It is (M, t) for τ ≤ 0 and constant over W. For τ ≥ 1 it is
(M'', t'') = (e_λ^*M, e_λ^{-1}(t)).

*Intervals for (M'', t'') near a point x_0 with λ(x_0) > 0.* Claim: there are ε > 0 and a neighbourhood of x_0 over which no point of Sing_i(M'') has |p_i - t''^i_j(x)| ≤ ε, for all i and j. If not, there are i, j and points (v_ν, p_ν, x_ν) in Sing_i(M'')
with x_ν → x_0 and p_{ν,i} - t''^i_j(x_ν) → 0. The points q_ν = e_{λ(x_ν)}(p_ν) are bounded, in all coordinates, because λ(x_ν) → λ(x_0) > 0. By (2), (v_ν, q_ν, x_ν) lies in Sing_i(M). M is proper over ℝ^n × X, so a subsequence
converges to a point (v, q, x_0) of the closed set Sing_i(M), and q_i = lim e(p_{ν,i}) = e(t''^i_j(x_0)) = t^i_j(x_0). This contradicts (M, t) in C(X). So near x_0 the intervals [t''_j - ε, t''_j + ε] are admissible.
(Without the bounded image the q_ν could run to infinity. This is why M has to be changed.)

*Admissible intervals form a convex set.* For fixed x the conditions a_j < t''_j < b_j and the order conditions are convex. If [a_j, b_j] and [a'_j, b'_j] both contain t''_j and avoid a set S ⊂ ℝ, their union is an interval that avoids S and contains
[(1-μ)a_j + μa'_j, (1-μ)b_j + μb'_j].

*Patching.* Over V the intervals e_λ^{-1}([a_j, b_j]) are defined, since |a_j|, |b_j| < c < r, and admissible by (2). The set O = {λ > 0} is covered by open sets O_α ⊂ O with admissible intervals. As λ = 1 outside V, the sets V and O_α cover X. A partition of
unity gives admissible intervals over X. Over W only V contributes, because O ∩ W is empty, and there e_λ is the identity; so the result is the given (a, b) over W. This is the element of T(X) we need. ∎

## 4. J → I

Let (M, a, b) in I(X) with box B, and let a lift be given over U: a family M~ over ℝ^n × U with M~ = M over the box and with the condition for the intervals [a_j, b_j]. For each i let m and r be the centre and half the length of
(a^i_0, b^i_{k_i}), and let e_σ be the product of the maps of section 1. For σ in [0,1] shrink the intervals:

    a_j^σ = (1 - σ/4) a_j + (σ/4) b_j,    b_j^σ = (1 - σ/4) b_j + (σ/4) a_j.

These are again ordered, a_j^σ < b_j^σ, and [a_j^σ, b_j^σ] ⊂ [a_j, b_j]. For σ > 0 they lie in the open interval (a_0, b_k), so in the image of e_σ. For σ = 0, e_σ is the identity.

*The element of J(X).* Let λ be as above. Put M^ = e_λ^*M~ over U, and M^ = e_1^*M over X \ closure(V). The second makes sense over all of ℝ^n, since the image of e_1 is the box. On the overlap λ = 1 and the two agree, since M~ = M over the box. The
intervals are e_λ^{-1}([a_j^λ, b_j^λ]). They are admissible by (2). Over W we have λ = 0, so this is the given lift.

*Concordance.* Over X × ℝ take σ = λ(x)θ(τ), the intervals e_σ^{-1}([a_j^σ, b_j^σ]), their box B', and the family e_σ^*M restricted to B'. This is defined: e_σ maps B' to the points with a_0^σ < q_i < b_k^σ, which lie in B. By (2) it is an element of I(X × ℝ).
For τ ≤ 0 it is (M, a, b), over W it is constant, and for τ ≥ 1 it is the restriction of (M^, intervals) to its box, because e_λ maps that box into B, where M~ = M. ∎

Together with the criterion, sections 2 to 4 prove the Theorem.

## 5. Variants
1. *Bounded manifolds.* Let I_b ⊂ I be the part where M is also bounded in the direction of ℝ^N. This can be read for each parameter alone, over compact sets of parameters, or uniformly over all parameters; the argument is the same for each reading.
   For σ in [0,1] let g_σ(v) = v / sqrt(1 + σ|v|^2). It is a diffeomorphism of ℝ^N onto an open subset, smooth in σ too, g_0 is the identity, |g_σ(v)| ≤ |v| and |g_1(v)| < 1. Apply g_σ to the coordinate v of the points of M. The image is again proper over B,
   hence closed in ℝ^N × B; the functions p_i do not change, and the framing and the parts are carried along. So g_1 maps I to I_b, and g_σ with σ = θ(τ) is a homotopy from the identity to g_1, on I and on I_b.
   All this commutes with the structure maps and with ℝ^N ⊂ ℝ^(N+1). So I_b → I is a levelwise homotopy equivalence.
2. *Which intervals.* Nothing is used about the position of b_j and a_{j+1}; the intervals may overlap or be disjoint. If the definition asks for more, the convexity in section 3 has to be checked again.
3. *The point.* The standard point (M = {0} × ℝ^n, all t = 0) lifts to T with the intervals [-1, 1], and its image in I is the standard point over the box (-1,1)^n.

## 6. Comparison with the printed definitions and with the Lean file
**I(X) and Calaque-Scheimbauer** (arXiv:1509.08906v2; Definition 5.1 for points, Definition 9.10 with Example 9.3 for framed l-simplices).
- *Parameters:* the extended simplex |Δ^l|_e, which is the affine simplex used here. No comparison with closed simplices is needed.
- *Intervals* (sections 4.2 and 4.3, Definition 4.8): smooth a_j < b_j with a_{j-1} ≤ a_j and b_{j-1} ≤ b_j, nothing about b_j and a_{j+1}; the intervals are read as [a_j, b_j] cut with the open box (Definition 4.10). The same as in I(X).
- *Manifold:* closed in V × box, proper over the box, submersive over the simplex, and p_{i,...,n} together with the parameter is submersive over the intervals of the direction i. As M is submersive over the simplex, this says that p_{i,...,n} is surjective on the vertical tangent space, as in I(X). The multi-simplicial maps restrict M to the smaller box (Definition 5.15).
- *Bounded:* they also ask that M is bounded. For l > 0 this can only mean the direction of V, since the extended simplex is not bounded. By section 5.1 it makes no difference, however it is read. They say the same about leaving the condition out (section 6.2.1).
- *Parts* (Definition 7.1): disjoint M_1, ..., M_m, each of them an element for the same intervals. Each part is then closed, so all are open and closed in the union.
- *Framing:* an isomorphism of the vertical tangent bundle with a trivial bundle; here it is taken to be smooth.
- *Not treated:* Definition 5.6, for bordisms without framing, also asks that M is trivial outside the closed simplex. Definition 9.10, for bordisms with a framing, does not ask this.
- Their PBord_n is the union over V, up to homotopy, and Bord_n is its completion. Maps into a complete target do not see the difference.
- Their own version with cut points (section 6.2.3) is only sketched there. C is therefore compared with I directly, not with that version.

**C(X) and `Cell`.** The fields `proper`, `cut`, `cut_mono`, `cut_smooth` and `transverse` are the conditions above; a function is smooth on the affine simplex exactly if it extends smoothly to ℝ^(l+1).
`SmoothAt` asks at each point p of M for a regular equation whose smoothness is only required at p, that is, C^r near p for each r. As this holds at every point of M, M is a smooth submanifold and the framing is smooth.
The number N is the same for all points of a `Cell`, which is the union over N.
