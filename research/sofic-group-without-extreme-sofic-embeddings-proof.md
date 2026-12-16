---
rg: 2
id: sofic-group-without-extreme-sofic-embeddings-proof
kind: route
title: The number of approximate symmetries of a piece drops along t, so an extreme embedding could be cut into two halves without isomorphic pieces; for property (T) an extreme embedding has one kind of pieces only
target: sofic-group-without-extreme-sofic-embeddings
requires: []
---

AT is the paper of Alekseev and Thom, arXiv:2608.05362v1. "For almost all `n`" means for a set of `n` in `ω`. "For most `x`" means for all `x ∈ X_n` outside a set whose proportion tends to 0 along `ω`. `o(1)` is a quantity that tends to 0 along `ω`.

Sections 0 to 4 prove Theorem 1. Let `G`, `B`, `t` be as there. Let `b_0 ∈ B` commute with `tBt^{-1}`, and let `b_1 ∈ B` with `b_0 b_1 ≠ b_1 b_0`. Let `S` be a finite symmetric generating set of `B`, and `F` the free group on `S`. For each `s ∈ S` fix a word `w_s ∈ F` that represents `s' = tst^{-1} ∈ B`, and fix words `β_0, β_1` for `b_0, b_1`.

Suppose that `Θ` is a sofic embedding of `G` whose class is an extreme point.

## 0. The pieces and their approximate isomorphisms

Represent `Θ|_B` by homomorphisms `α_n: F -> Sym(X_n)`. By AT, Theorem 2.5 (Kun) and Lemmas 3.2 and 3.4, after a negligible change of the sets `X_n`, which carries all of `Θ` along (AT, Lemma 2.4), the following holds. (The permutations `α_n(s)` change at a proportion `o(1)` of the points, which does not change `Θ`, and some points are left out. The class `[Θ]` stays the same by Păunescu, arXiv:1112.2195, Section 2.3 with `p = 1`: if `X'_n ⊆ X_n` misses a proportion `o(1)`, then `|X'_n|` copies of `X_n` and `|X_n|` copies of `X'_n` agree on `X'_n × {1..|X'_n|}`, which is almost everything.) The orbits of `α_n(F)`, called *pieces*, are expanders with one constant `h > 0`: if `A` is a subset of a piece `Z` and `|A| ≤ |Z|/2`, then at least `h|A|` pairs `(x, s) ∈ A × S` have `α_n(s)x ∉ A`.

For a partial bijection `b: Z ⇢ W` between pieces, AT use three *defects*: the proportion of `Z` outside the domain, the proportion of `W` outside the range, and

    Δ(b) = |{(x, s) ∈ Z × S : b(x) or b(α_n(s)x) is not defined, or b(α_n(s)x) ≠ α_n(s)b(x)}| / |Z|.

The distance `d(b, c)` of two partial bijections `Z ⇢ W` is the proportion of the points of `Z` at which they are not both defined and equal. There are numbers `ε_n, q_n -> 0` and constants `C, ρ > 0` such that for almost all `n`, with *allowed* meaning that all three defects are at most `ε_n`:

- **(F1)** A partial bijection `b` between pieces with all three defects at most `ρ` has distance at most `CΔ(b) + ε_n` from an allowed one (AT, Proposition 3.3, applied as in Lemma 3.4(i) and in the proof of Proposition 4.5).
- **(F2)** Two allowed maps `Z ⇢ W` have distance at most `q_n` or at least `1 - q_n`. In the first case they are called equivalent (AT, Lemmas 3.4(ii) and 4.2).
- **(F3)** The classes of allowed maps are the arrows of a finite groupoid whose objects are the pieces (AT, Lemma 4.2). Two pieces are *isomorphic* if there is an arrow between them. Then the quotient of their sizes is at least `1 - ε_n`.

For a piece `Z` let `g(Z) ≥ 1` be the order of the finite group of all arrows `Z -> Z`. Isomorphic pieces have the same `g`. For `x ∈ X_n` let `Z(x)` be its piece, `s(x) = |Z(x)|` and `g(x) = g(Z(x))`.

Let `τ_n ∈ Sym(X_n)` represent `Θ(t)`, and `α'_n(s) = α_n(w_s)`. Then

    τ_n α_n(s) x = α'_n(s) τ_n x   for all s ∈ S, for most x.                (1)

## 1. What an extreme point gives

**Lemma.** Let `Y_n ⊆ X_n` be unions of pieces, with `τ_n Y_n = Y_n` up to a set of proportion `o(1)`, and let the proportion of `Y_n` stay away from 0 and 1. Then for most `x ∈ X_n \ Y_n` the piece `Z(x)` is isomorphic to a piece in `Y_n`.

*Proof.* The sets `Y_n` define a projection `p` that commutes with `Θ(B)` and `Θ(t)`, so with `Θ(G)`. By Păunescu (arXiv:1112.2195, Lemma 2.9), `[Θ_p] = [Θ] = [Θ_{1-p}]` for an extreme point, where `Θ_p` is the restriction of `Θ` to the sets `Y_n`. By the definition of the classes there are numbers `k_n, m_n` and bijections

    v_n: (X_n \ Y_n) × {1..k_n} -> Y_n × {1..m_n}

with `v_n(α_n(s)x, a) = α_n(s)v_n(x, a)` for all `s ∈ S` and all points `(x, a)` outside a proportion `ε'_n = o(1)`; here `F` acts on the first coordinate. By that definition the two sets have exactly the same size, so `v_n` is a bijection.

The orbits on both sides are copies of pieces. For an orbit `Q` on the left and an orbit `Q'` on the right let `P = Q ∩ v_n^{-1}(Q')`. If `y ∈ P` and `α_n(s)y ∈ Q \ P`, then `y` or `α_n(s)y` is an exception. So the number of all such pairs, over all `Q, Q'`, is `o(1)` times the number of all points. By expansion the sets `P` with `|P| ≤ |Q|/2` contain together a proportion `o(1)`, and the sum of `|Q \ P|` over the sets `P` with `|P| > |Q|/2` is a proportion `o(1)`. The same holds for `v_n^{-1}`. So for most points `y` on the left, the orbits `Q` of `y` and `Q'` of `v_n(y)` satisfy `|Q \ v_n^{-1}Q'| = o(1)|Q|` and `|Q' \ v_n Q| = o(1)|Q'|`, and the restriction of `v_n` is a partial bijection `Q ⇢ Q'` with all three defects `o(1)`. By (F1) there is an allowed map between these pieces. ∎

## 2. All pieces have about the same size

For `x ∈ X_n` let `Z = Z(x)`, `W = Z(τ_n x)` and `P = Z ∩ τ_n^{-1}(W)`. If `y ∈ P` and `α_n(s)y ∉ P`, then `τ_n α_n(s)y ∉ W`, while `α'_n(s)τ_n y ∈ W`; so (1) fails at `y`. As in the lemma, expansion of the pieces `Z` gives numbers `η_n -> 0` with

    |Z \ P| ≤ η_n|Z|,  in particular  s(τ_n x) ≥ (1 - η_n)s(x),   for most x.       (2)

**Claim.** There are numbers `λ_n` such that `s(x) = (1 + o(1))λ_n` for most `x`.

*Proof.* Let `λ_n` be a median of `s`. If the claim is false, there are `κ, c > 0` and numbers `a_n` such that for almost all `n` both `{s ≤ a_n}` and `{s ≥ (1 + κ)a_n}` have proportion at least `c`. Choose `δ_n -> 0` with `δ_n ≥ (η_n + ε_n)^{1/2}` and `δ_n > 0`. The interval from `a_n` to `(1 + κ)a_n` contains a number of disjoint intervals `(l, (1 + δ_n)l]` that tends to infinity. So for one of them, with `l = l_n`, the *window* `{l_n < s ≤ (1 + δ_n)l_n}` has proportion `o(1)`. Let `Y_n = {s ≤ l_n}`. It is a union of pieces, and its proportion lies between `c` and `1 - c`. If `x` is neither in `Y_n` nor in the window, then by (2), for most such `x`, `s(τ_n x) ≥ (1 - η_n)(1 + δ_n)l_n > l_n`. So `τ_n` maps the complement of `Y_n` into itself up to a proportion `o(1)`, and `τ_n Y_n = Y_n` up to `o(1)`. By the lemma some piece `Z` outside `Y_n` and outside the window is isomorphic to a piece `Z'` in `Y_n`. But `|Z'|/|Z| < 1/(1 + δ_n) < 1 - ε_n` for almost all `n`, against (F3). ∎

By the claim and (2), for most `x` also `|W \ τ_n(P)| = o(1)|W|`. So for most `x` the restriction

    θ: Z ⇢ W,  θ = τ_n on P,

is a partial bijection that misses only a proportion `o(1)` of `Z` and of `W`, and `θ(α_n(s)y) = α'_n(s)θ(y)` for all `s` and for all `y ∈ Z` outside a proportion `o(1)`.

## 3. The number of symmetries drops along t

**Claim.** `g(τ_n x) ≤ g(x) - 1` for most `x`.

*Proof.* Let `x` be such that `θ: Z ⇢ W` is as above with small errors, and such that the following two facts, which hold for most points of `X_n`, hold for most points of `W`: `α_n(β_0)` commutes with all `α'_n(s)`, and `α_n(β_0 β_1)y ≠ α_n(β_1 β_0)y`. This is so for most `x`. The first fact comes from `b_0 s' = s' b_0`, the second from `b_0 b_1 ≠ b_1 b_0`, since `Θ` is a sofic embedding.

*An injection.* Let `c: W ⇢ W` be allowed. It commutes with each `α_n(s)` outside a proportion `ε_n` of `W`, so with each `α'_n(s) = α_n(w_s)` outside a proportion `o(1)` that does not depend on `c`. So `c^θ = θ^{-1} c θ: Z ⇢ Z` has all three defects `o(1)`, and by (F1) there is an allowed map `Φ(c): Z ⇢ Z` with `d(c^θ, Φ(c)) = o(1)`. If `c` and `c'` are not equivalent, then `d(c, c') ≥ 1 - q_n`, so `d(c^θ, c'^θ) ≥ 1 - o(1)`, and `Φ(c), Φ(c')` are not equivalent. So `Φ` gives an injective map from the arrows `W -> W` to the arrows `Z -> Z`.

*One more arrow.* `α_n(β_0)` maps `W` onto `W` and commutes with all `α'_n(s)` at most points of `W`. So `e = θ^{-1} α_n(β_0) θ` has all three defects `o(1)` too, and there is an allowed map `e': Z ⇢ Z` with `d(e, e') = o(1)`. Suppose that `e'` is equivalent to `Φ(c)` for an allowed map `c: W ⇢ W`. Then `d(e, c^θ) = o(1)`, so `c` and `α_n(β_0)` agree on `W` outside a proportion `o(1)`. Since `c` commutes with `α_n(β_1)` outside a proportion `o(1)`, so does `α_n(β_0)`, on `W`. This contradicts the second fact.

So the class of `e'` is not in the image of the injection, and `g(Z) ≥ g(W) + 1`. ∎

## 4. The cut

For a natural number `c` let `V_n(c) = {x ∈ X_n : g(x) ≤ c}`. It is a union of pieces. By Section 3, `τ_n V_n(c) ⊆ V_n(c - 1)` up to a set of proportion `o(1)` that does not depend on `c`. So the proportion of `V_n(c)` exceeds that of `V_n(c - 1)` by at most `o(1)`, uniformly in `c`. The set `V_n(0)` is empty, and `V_n(c) = X_n` for large `c`. Let `c_n` be the least `c` for which `V_n(c)` has proportion at least `1/2`. Then the proportion of `Y_n = V_n(c_n)` is `1/2 + o(1)`. Moreover `τ_n Y_n ⊆ V_n(c_n - 1) ⊆ Y_n` up to `o(1)`, so `τ_n Y_n = Y_n` up to `o(1)`.

By the lemma some piece `Z` outside `Y_n` is isomorphic to a piece `Z'` in `Y_n`. Then `g(Z) = g(Z') ≤ c_n < g(Z)`, a contradiction. This proves Theorem 1. ∎

## 5. The corollary

Let `R`, `B = EL_3(R)`, `φ` and `G = <B, t | tbt^{-1} = φ(b)>` be as in Section 2 of `sofic-groups-without-ergodic-centralizer-proof`. It is shown there that `B` is finitely generated with property (T), that a non-abelian group `SL_3(F_2) ⊂ B` commutes with `φ(B) = tBt^{-1}`, and that `G` is finitely generated and sofic. So Theorem 1 applies to `G`, and `Sof(G, P^ω)` is not empty.

**Where extremality is used in Theorem 1.** Only through the lemma, for two cuts: by size and by the number of symmetries. Both cuts are preserved by `G`. For a general sofic embedding of `G` the first step already fails: in the obvious models of `G` the element `t` moves pieces to larger pieces.

## 6. Proof of Theorem 2

Let `G` be an infinite sofic group with property (T), `S` a finite symmetric generating set and `F` the free group on `S`. Everything in Section 0 up to (F3), and the lemma of Section 1 without the condition on `t`, holds for each sofic embedding of `G` itself, with `B = G`.

**(a) Pieces that are large and good.** Take a sofic embedding of `G` and its pieces. For given `r` and `δ > 0` there are, for almost all `n`, pieces in which all but a proportion `δ` of the points have the same `r`-ball as the Cayley graph of `G` (AT, Lemma 3.2). Such a piece has at least as many points as a ball of radius `r` in `G`. With `δ = 1/i` and `r ≥ i` for `i = 1, 2, ...`, where `r` is so large that the `r`-ball of `G` has at least `2|Z_{i-1}|` points, we get a sequence of finite transitive `F`-sets `Z_1, Z_2, ...`, all expanders with the constant `h`, which is a sofic approximation of `G`, and with `|Z_{i+1}| ≥ 2|Z_i|`. The sofic embedding given by this sequence is an expander, so it is an extreme point (arXiv:2107.01236, Proposition 5.13).

**(b) An extreme embedding has one kind of pieces.** Let `[Ψ]` be an extreme point. *Then, for any `ε_n` with which (F1) to (F3) hold, there is one isomorphism class of pieces that contains most points.* Otherwise there is `δ > 0` such that for almost all `n` every isomorphism class has proportion at most `1 - δ`. Adding classes until the proportion exceeds `δ/2` gives a union `Y_n` of classes with proportion between `δ/2` and `1 - δ/2`. By the lemma some piece outside `Y_n` is isomorphic to a piece in `Y_n`, against the choice of `Y_n`.

**(c) An embedding with many kinds of pieces.** For `n ≤ i ≤ 2n` take `m_i` copies of `Z_i`, where `m_i` is the integer part of `M/|Z_i|` and `M = M_n ≥ |Z_{2n}|`. These copies have together between `M/2` and `M` points. Let `X_n` be the union of all these copies for `n ≤ i ≤ 2n`. This gives a sofic embedding `Θ` of `G`, in which the copies of one `Z_i` have proportion at most `2/(n + 1)`.

**(d) It is far from all finite mixtures of extreme points.** Suppose that `[Θ]` is in the closed convex hull. Let `ε > 0`. By the definition of the metric (arXiv:1112.2195, Section 1.4) there are extreme points `[Ψ_1], ..., [Ψ_m]`, a mixture `Ψ` of them on sets `X'_n`, numbers `k_n, l_n`, and bijections `v_n: X_n × {1..k_n} -> X'_n × {1..l_n}` that commute with all `s ∈ S` outside a proportion `ε`, for almost all `n`. The numbers `C` and `ρ` in (F1) and `h` depend only on `G` and `S`, so `ε` can be fixed first, as small as needed below. We may assume that each `Ψ_j` has positive weight.

*Common pieces.* Before choosing `v_n`, fix pieces for each `Ψ_j` by Kun's theorem, with the same `h`; this does not change the classes. The pieces of `Ψ` are then copies of pieces of the `Ψ_j`, and those of `Θ` are the copies of the `Z_i`. The sets `X_n × {1..k_n}` and `X'_n × {1..l_n}` have the same size. Their disjoint union gives a sofic embedding of `G` whose orbits are all expanders with the constant `h`, so no permutation has to be changed. Apply AT, Lemmas 3.2 and 3.4, to it, and leave out a piece always together with all its copies. What is left out has proportion `o(1)` in the union, hence also in `X_n`, in `X'_n` and in the part of each `Ψ_j`. So (F1) to (F3) hold with one `ε_n` for all remaining pieces of `Θ` and `Ψ`, and (b) holds for each `Ψ_j` with this `ε_n`. The points `y` for which `y` or `v_n(y)` was left out have proportion `o(1)` and count as exceptions.

*Comparison.* The argument in the lemma, with `ε` in place of `o(1)`, shows: if `ε` is small enough, depending only on `h`, `ρ` and `S` (so `ε`, and then `m`, are fixed before `n`), then for at least half of the points `y` of `X_n × {1..k_n}` the restriction of `v_n` to the orbit of `y`, cut down to the orbit of `v_n(y)`, has all three defects at most `ρ`. By (F1) the piece of `y` is then isomorphic to the piece of `v_n(y)`. By (b), applied to `Ψ_1, ..., Ψ_m`, most points of `X'_n` lie in the pieces of at most `m` isomorphism classes. So a proportion of at least `1/2 - o(1)` of the points of `X_n` lies in pieces of at most `m` isomorphism classes.

On the other hand copies of `Z_i` and `Z_j` with `i ≠ j` are not isomorphic by (F3), since their sizes differ at least by the factor 2. So each class has proportion at most `(2 + o(1))/(n + 1)` in `X_n`, and `m` classes have at most `(2 + o(1))m/(n + 1)`. Here `m` does not depend on `n`. This is a contradiction for large `n`. ∎

