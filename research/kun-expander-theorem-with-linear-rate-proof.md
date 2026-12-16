---
rg: 2
id: kun-expander-theorem-with-linear-rate-proof
kind: route
title: Take the best decomposition of the model into expanders and garbage; if it were worse than a constant times the number of bad points, then cutting the garbage, melting all borders by averaging, and trimming would give a better one
target: kun-expander-theorem-with-linear-rate
requires: []
---

`Γ`, `S`, `F`, `V` and `∂A` are as in the claim. Put `m = 2|S|`. A *step* is the application of a letter `s` or `s^{-1}` with `s ∈ S`. Each `s` is a permutation of the finite set `V`, so as many points leave a set `A` under `s` as enter it. Summed over `S`:

    |{(x, s) : x ∉ A, sx ∈ A}| = |∂A|.                                   (1)

For `A ⊆ W ⊆ V` let `∂_W A` be the set of the pairs `(x, s) ∈ ∂A` with `sx ∈ W`.

## 1. The identity

In the real group ring of `F` let `D = (1/4|S|) Σ_{s ∈ S} (2 - s - s^{-1})`. Its image in `R[Γ]` is `Δ/2`, with `Δ = 1 - (1/|S|)Σ_{s ∈ S} s`, since `S` is symmetric. By Ozawa's Main Theorem (arXiv:1312.5431), applied to the uniform measure on `S`, there are `λ > 0` and `η_1, ..., η_l ∈ R[Γ]` with `Δ² - λΔ = Σ_i η_i^* η_i`. Since `Δ = (1/2|S|)Σ_s (1 - s)^*(1 - s)` is a sum of squares, one may make `λ` smaller. Let `0 < λ < 1` and `κ = λ/2`. Then `(Δ/2)² - κ(Δ/2) = (1/4)(Δ² - λΔ)` is a sum of squares. Lift the elements `η_i/2` to elements `ξ_i ∈ R[F]`. The kernel of `R[F] -> R[Γ]` is spanned by the differences of words with the same image. So

    D² - κD = Σ_i ξ_i^* ξ_i + Σ_j c_j (u_j - v_j),                         (2)

a finite sum with real `c_j` and with words `u_j, v_j` that are equal in `Γ`. These are the words of the theorem. We fix (2) once and for all, and put `C_0 = Σ_j |c_j|`.

Let `F` act on `V`. It acts on the real Hilbert space `ℓ²(V)` by `w δ_x = δ_{wx}`, so `R[F]` acts too. We have `⟨(2 - s - s^{-1})f, f⟩ = ‖f - sf‖²`, so

    ⟨Df, f⟩ = (1/4|S|) Σ_s ‖f - sf‖²,    0 ≤ D ≤ 1,    ⟨Dχ_A, χ_A⟩ = |∂A|/m.        (3)

For the last equation note `‖χ_A - sχ_A‖² = 2|sA \ A|`, and use (1). We call `E(A) = |∂A|/m` the *energy* of `A`. As `|∂A| ≤ |S||A|`, it is at most `|A|/2`.

Let `B` be the set of the *bad* points, that is, the points `x` with `u_j x ≠ v_j x` for some `j`. For `f: V -> [0, 1]` we have `⟨(u_j - v_j)f, f⟩ = Σ_x f(x)(f(u_j x) - f(v_j x))`. Only the points `x ∈ B` contribute, each at most `f(x)`. So (2) gives

    ‖Df‖² ≥ κ⟨Df, f⟩ - C_0⟨f, χ_B⟩    for every f: V -> [0, 1].                       (4)

Let `P = 1 - D = 1/2 + (1/4|S|)Σ_s (s + s^{-1})` be the averaging operator, `0 ≤ P ≤ 1`. It maps functions with values in `[0, 1]` to such functions and preserves the sum of the values. Let `ϱ = (1 - κ)^{1/2}`.

## 2. Melting a border

**Lemma 1.** Let `T ⊆ V`, let `K ≥ 1` be an integer, `r = ϱ^K`, `E = E(T)` and `A = C_0 Σ_{k<K} ⟨χ_T, P^k χ_B⟩`. There is a number `t` with `1/2 < t < 2/3` such that the set `U = {P^K χ_T > t}` satisfies

    (i)   |U △ T| ≤ (18/κ)(E + A),
    (ii)  E(U) ≤ (64/√κ)(rE + A/r),
    (iii) χ_U ≤ 2P^K χ_T.

*Proof.* Let `f_k = P^k χ_T`, `e_k = ⟨Df_k, f_k⟩` and `f = f_K`. Then `e_0 = E` and `⟨f_k, χ_B⟩ = ⟨χ_T, P^k χ_B⟩`. Since `D³ ≤ D²`,

    e_{k+1} = ⟨D(1 - D)² f_k, f_k⟩ ≤ e_k - ‖Df_k‖² ≤ (1 - κ)e_k + C_0⟨χ_T, P^k χ_B⟩.      (5)

So `e_K ≤ r²E + A`. If we write (5) as `κe_k ≤ e_k - e_{k+1} + C_0⟨χ_T, P^k χ_B⟩` and sum over `k < K`, we get `Σ_{k<K} e_k ≤ (E + A)/κ`.

*The distance from f to χ_T.* Since `0 ≤ 1 - P^K ≤ 1` and `1 - P^K = Σ_{k<K} DP^k`,

    ‖χ_T - f‖² ≤ ⟨(1 - P^K)χ_T, χ_T⟩ = Σ_{k<K} ⟨DP^k χ_T, χ_T⟩ ≤ 2Σ_{i<K} e_i ≤ (2/κ)(E + A).

For the second inequality: if `k = 2i` or `k = 2i + 1`, then `⟨DP^k χ_T, χ_T⟩ ≤ ⟨DP^{2i} χ_T, χ_T⟩ = e_i`.

*Level sets.* For `1/2 < t < 2/3` let `U_t = {f > t}`. This gives (iii). On `U_t △ T` the functions `f` and `χ_T` differ by at least `1/3`, so `|U_t △ T| ≤ 9‖χ_T - f‖²`. This gives (i).

The pair `(x, s)` belongs to `∂U_t` exactly when `f(sx) ≤ t < f(x)`. So `∫_{1/2}^{2/3} |∂U_t| dt` is the sum over all pairs with `f(sx) < f(x)` of the length of `(f(sx), f(x)) ∩ (1/2, 2/3)`. By (3) the sum of `|f(x) - f(sx)|²` over all pairs is `4|S|e_K = 2m·e_K`.

- Pairs with positive length and with `f(x) ≤ 3/4` or `f(sx) ≥ 1/4`. Then `x` or `sx` lies in `{1/4 ≤ f ≤ 3/4}`. This set has at most `16‖χ_T - f‖²` points, so there are at most `(32m/κ)(E + A)` such pairs. By the Cauchy-Schwarz inequality they contribute at most `((32m/κ)(E + A)·2m·e_K)^{1/2} = (8m/√κ)((E + A)e_K)^{1/2}`.
- Pairs with `f(x) > 3/4` and `f(sx) < 1/4`. Each contributes `1/6`, which is less than `(4/3)|f(x) - f(sx)|²`. Together they contribute at most `(8/3)m·e_K`.

The interval has length `1/6`. So there is a `t` with `E(U_t) = |∂U_t|/m ≤ (48/√κ)((E + A)e_K)^{1/2} + 16e_K`. Now `(E + A)(r²E + A) ≤ (rE + A/r)²` and `r²E + A ≤ rE + A/r`, as `r ≤ 1`. As `κ < 1`, (ii) follows. ∎

**Iteration.** From now on let `K` be the least integer with `p = (64/√κ)ϱ^K ≤ 1/2`, and let `J ≥ 1`. For `T ⊆ V` put `T_0 = T`, and let `T_{j+1}` be the set that Lemma 1 gives for `T_j`. We write `M_J(T) = T_J` for the *melted* set. By (iii), `χ_{T_j} ≤ 2^j P^{jK} χ_T`. So the number `A_j` that belongs to `T_j` satisfies `A_j ≤ 2^j C_0 Σ_{jK ≤ k < (j+1)K} ⟨χ_T, P^k χ_B⟩`, and with

    g = Σ_{k<JK} P^k χ_B     we get     Σ_{j<J} A_j ≤ 2^J C_0 ⟨χ_T, g⟩.

By (ii), `E(T_{j+1}) ≤ pE(T_j) + q A_j` with `q = 64/(√κ·ϱ^K)`. Hence `E(T_J) ≤ p^J E(T) + qΣA_j` and `Σ_{j<J} E(T_j) ≤ 2E(T) + 2qΣA_j`. Let `c = 36/(κm)`. With (i) the set `U = M_J(T)` satisfies

    |U △ T| ≤ c|∂T| + C_1⟨χ_T, g⟩,    |∂U| ≤ p^J|∂T| + C_1⟨χ_T, g⟩,        (6)

where `C_1` depends only on (2) and on `J`. Two more facts:

    if T and T' are disjoint, then M_J(T) and M_J(T') are disjoint;                      (7)
    if T_1, T_2, ... are disjoint, then Σ_i ⟨χ_{T_i}, g⟩ ≤ Σ_x g(x) = JK|B|.              (8)

For (7) note that `P^K χ_T + P^K χ_{T'} ≤ 1`, so the two functions are not both larger than `1/2` at one point.

**Proof of the Proposition.** Take `K_0 = K`. If no bad point can be reached from `T` in fewer than `JK_0` steps, then `⟨χ_T, P^k χ_B⟩ = 0` for `k < JK_0`, so `⟨χ_T, g⟩ = 0`. By (6), `U = M_J(T)` is as claimed. ∎

## 3. The best decomposition

Let `γ = 1/(4c)` and `h = 1/(200c)`. A family `𝒫` of disjoint nonempty subsets of `V` is called *good* if for every `P ∈ 𝒫` and every nonempty `A ⊆ P` with `|A| ≤ |P|/2`

    |∂_P A| ≥ h|A|.                                                        (9)

Let `G = V \ ∪𝒫` be the garbage, `Q = Σ_{P ∈ 𝒫} |∂P|`, and `Φ(𝒫) = M·Q + |G|`, with a constant `M ≥ 1` that is chosen below. The empty family is good. So there is a good family `𝒫` with the least value of `Φ`. We fix it.

**Claim.** There is a constant `C_2`, depending only on (2), and a good family `𝒫'` with `Φ(𝒫') ≤ Φ(𝒫)/2 + C_2|B|`.

Since `Φ(𝒫) ≤ Φ(𝒫')`, the claim gives `Φ(𝒫) ≤ 2C_2|B|`.

**The theorem follows.** Outside `∪𝒫` let every `s ∈ S` act trivially. On a set `P ∈ 𝒫` keep `x -> sx` where `x` and `sx` are both in `P`. This is an injective map from a subset of `P` to `P`, so it can be completed to a permutation of `P`. (If the given permutations of `s` and `s^{-1}` are inverse to each other, one can keep this: complete both together, and by fixed points if `s = s^{-1}`.) The changed points lie in `G`, or they are points `x ∈ P` with `sx ∉ P` for some `s`. So there are at most `|G| + Q ≤ 2C_2|B|` of them. For `A ⊆ P` the new boundary contains `∂_P A`. So by (9) `P` is one orbit, and it is an expander with the constant `h`. The points of `G` are fixed. ∎

**The constants.** They are chosen in this order: `L = 2 + 4|S|/γ`, `L_1 = c(11L + 5)`, `M = max(1, 8L_1)`, `ε = 2/M`; then `J` with `p^J ≤ min(1/32, hc, ε/(4m))`; then `C_1` from (6); then `δ > 0` with `C_1 δ ≤ min(1/4, ε/(8m))`. All depend only on (2). In the rest of the proof `C` stands for constants of this kind, not always the same. The first ones (`c`, `γ`, `h`, `L`, `L_1`, `M`) do not depend on `J`. This matters, and we write them out.

### Step 1: cutting the garbage

Let `N = {x ∈ G : g(x) > δ}`. By (8), `|N| ≤ C|B|`. Let `R_1 = G \ N`. Suppose that `R_i` is defined. If `R_i` has a nonempty subset `T` with `|∂T| < γ|T|`, let `T_i` be one with the least number of points, `U_i = M_J(T_i)`, `P_i' = U_i ∩ R_i` and `R_{i+1} = R_i \ P_i'`. If there is no such `T`, stop, and call the rest `R_∞`.

Since `T_i` does not meet `N`, we have `C_1⟨χ_{T_i}, g⟩ ≤ C_1 δ|T_i| ≤ |T_i|/4`. By (6), `|U_i △ T_i| < |T_i|/2`. As `T_i ⊆ R_i`,

    |T_i|/2 < |P_i'| ≤ |U_i| < 3|T_i|/2.

So the process stops, and `Σ|T_i| ≤ 2Σ|P_i'| ≤ 2|G|`. If `A ⊆ P_i'` is nonempty and `|A| ≤ |P_i'|/2`, then `A ⊆ R_i` and `|A| < |T_i|`. So by the choice of `T_i`

    |∂A| ≥ γ|A|.                                                           (10)

The sets `P ∈ 𝒫`, `N`, `P_1', P_2', ...` and `R_∞` form a partition of `V`. Let `Z` be the number of pairs `(x, s)` for which `x` and `sx` lie in different sets of this partition. By (1) at most `2Q` of these pairs touch a set of `𝒫`, and at most `m|N|` touch `N`. Let `(x, s)` be one of the others. The two points lie in `P_i'` and in `R_i \ P_i'` for some `i`, so one of them is in `U_i` and the other one is not. By (1) there are at most `2Σ|∂U_i|` such pairs. By (6) and `|∂T_i| ≤ |S||T_i|`

    2Σ_i |∂U_i| ≤ (m p^J + 2C_1δ)Σ|T_i| ≤ ε|G|.

So

    Z ≤ 2Q + ε|G| + C|B|.                                                  (11)

By the end of the process `|∂A| ≥ γ|A|` for every nonempty `A ⊆ R_∞`. In particular `|R_∞| ≤ Z/γ = 4cZ`.

### Step 2: melting all borders at once

Let `𝒫_1` be the family of all `P ∈ 𝒫` and all `P_i'`. For `P ∈ 𝒫_1` let `W = W(P) = M_J(P)` and `d(P) = |W △ P|`. By (7) the sets `W(P)` are disjoint. This is why the levels are above `1/2`. By (6) and (8)

    Σ_P |∂P| ≤ Z,     Σ_P d(P) ≤ cZ + C|B|,     Σ_P |∂W(P)| ≤ p^J Z + C|B|.                 (12)

### Step 3: loose sets are small

**Lemma 2.** There is a constant `C_3` of the kind above such that the following holds. Let `P ∈ 𝒫_1`, `W = W(P)`, and let `A ⊆ W` with `|A| ≤ |W|/2` and `|∂_W A| ≤ γ|A|`. Then `|A| ≤ z(P)`, where

    z(P) = 2d(P) + 8c|∂P| + 4c|∂W| + C_3⟨χ_W, g⟩.

*Proof.* Let `U = M_J(A)` and `A' = U ∩ P`. We show that

    |A| ≤ d(P) + |U △ A| + |∂U|/h + |∂P|/γ.                                         (13)

Let `Y = A'` or `Y = P \ A'`. Every pair in `∂Y` leaves `P`, or it leaves or enters `U`; and pairs in `∂_P Y` do the latter. So by (1) `|∂Y| ≤ |∂U| + |∂P|` and `|∂_P Y| ≤ |∂U|`. If moreover `|Y| ≤ |P|/2`, then by (9) for `P ∈ 𝒫` and by (10) for `P = P_i'`

    |Y| ≤ |∂U|/h + |∂P|/γ.

*If `|A'| ≤ |P|/2`,* take `Y = A'`. As `|A| ≤ |A \ U| + |A \ P| + |A'|` and `A \ P ⊆ W \ P`, (13) follows.

*If `|A'| > |P|/2`,* take `Y = P \ A'`. Then `|P| = |A'| + |Y| ≤ |A| + |U △ A| + |Y|`, and `2|A| ≤ |W| ≤ |P| + d(P)`. Together these give (13).

Now `|∂A| ≤ |∂_W A| + |∂W| ≤ γ|A| + |∂W|`. By (6) and `p^J ≤ hc`

    |U △ A| + |∂U|/h ≤ 2c|∂A| + C⟨χ_A, g⟩ ≤ |A|/2 + 2c|∂W| + C⟨χ_W, g⟩.

Put this into (13). ∎

By (12) and (8), and as `p^J ≤ 1/32`,

    Σ_P z(P) ≤ (2c + 8c + 4cp^J)Z + C|B| ≤ 11cZ + C|B|.                                  (14)

### Step 4: trimming

Let `P ∈ 𝒫_1` and `W = W(P)`. If `|W| ≤ L·z(P)`, throw `W` into the garbage. Otherwise let `A_0` be, among the subsets `A` of `W` with `|A| ≤ |W|/2` and `|∂_W A| ≤ h|A|`, one with the largest number of points; the empty set is allowed. By Lemma 2 `|A_0| ≤ z(P)`. Let `W' = W \ A_0`. This set is not empty. Let `𝒫'` be the family of all these sets `W'`.

*𝒫' is good.* Suppose that `A ⊆ W'` is nonempty, `|A| ≤ |W'|/2` and `|∂_{W'}A| < h|A|`. A pair in `∂_W(A ∪ A_0)` lies in `∂_{W'}A` or in `∂_W A_0`. So `|∂_W(A ∪ A_0)| ≤ h|A ∪ A_0|`. By the choice of `A_0` this is only possible if `|A ∪ A_0| > |W|/2`. So

    |A| > |W|/2 - z(P) ≥ (L/2 - 1)z(P) = (2|S|/γ)z(P).

Hence `|∂_W A| ≤ |∂_{W'}A| + |S||A_0| ≤ h|A| + |S|z(P) ≤ (h + γ/2)|A| ≤ γ|A|`. By Lemma 2 `|A| ≤ z(P)`. But `2|S|/γ > 1`, since `γ = κm/144 < |S|`. This is a contradiction, also if `z(P) = 0`.

*The new Q.* A pair in `∂W'` lies in `∂W`, or it enters `A_0` from `W'`. By (1) at most `|∂A_0| ≤ h|A_0| + |∂W|` pairs enter `A_0`. So by (12) and (14)

    Q(𝒫') ≤ 2Σ|∂W(P)| + hΣz(P) ≤ (2p^J + 11ch)Z + C|B| ≤ Z/8 + C|B|.

*The new garbage.* A point outside all `W'` lies in some `W` that was thrown away, or in some `A_0`, or in `P \ W(P)` for some `P ∈ 𝒫_1`, or in `N`, or in `R_∞`. As `L ≥ 1`,

    |G(𝒫')| ≤ LΣz(P) + Σd(P) + |N| + |R_∞| ≤ (11cL + c + 4c)Z + C|B| = L_1 Z + C|B|.

*Together,* by `L_1 ≤ M/8` and (11),

    Φ(𝒫') ≤ (M/8 + L_1)Z + C|B| ≤ (M/4)(2Q + ε|G|) + C|B| = (MQ + |G|)/2 + C|B|.

This proves the claim, and the theorem. ∎

## 4. The rate cannot be improved

Suppose that `Γ` has transitive actions on arbitrarily large finite sets. Let `h' > 0`, and take such an action with `n > 1/h'` points. Let `Z_1` and `Z_2` be two copies of it. Take one `s ∈ S` and one point in each copy, and exchange the images of these two points under `s`. This joins two cycles of `s` to one cycle and changes nothing else, so `Z_1 ∪ Z_2` is one orbit of the new action of `F`. There is only one pair in `∂Z_1`, so this orbit is not an expander with the constant `h'`. The number of bad points is at most a constant `C'` that depends only on the words `u_j`, `v_j`.

Now let `V` be a disjoint union of copies of `Z_1 ∪ Z_2`. Then `b ≤ C'/2n`. For `n > 1/h` we have `b > 0`, by the theorem itself. If the action of `F` is changed at a proportion less than `1/2n` of the points, then at least one copy has no changed point. It is still an orbit, and not an expander with the constant `h'`. So one has to change a proportion of at least `1/2n ≥ b/C'` of the points.

## 5. How it is used for sofic approximations

Let `σ` be any homomorphism from `Γ` to a metric ultraproduct `∏_ω Sym(X_n)`, for example a sofic embedding. Choose permutations of `X_n` that represent the elements `σ(s)`. Since `σ(u_j) = σ(v_j)`, the proportion `b_n` of the bad points tends to 0 along `ω`. So the theorem gives Kun's theorem in the form in which it is quoted by Alekseev and Thom (arXiv:2608.05362, Theorem 2.5): after a change at a proportion `o(1)` of the points all orbits, except for a proportion `o(1)` of fixed points, are expanders with one constant `h`, which depends only on `Γ` and `S`.

The Proposition contains Proposition 3.3 of Kun and Thom, arXiv:1901.03963 (Proposition 11 of Kun), up to the constant in front of `|∂T|`: for every `α > 0` there is a radius such that every `T` whose points have correct balls of this radius is close to a set `U` with `|∂U| ≤ α|U|`. Indeed, if `|∂T| ≤ |T|/(2c)`, then `|U| ≥ |T|/2`, and `|∂U| ≤ 2^{-J}|S||T| ≤ 2^{1-J}|S||U|`. If `|∂T| > |T|/(2c)`, take `U = ∅`; then `|U △ T| = |T| < 2c|∂T|`. A ball of radius `JK_0 - 1 + r_0` is enough, where `r_0` is the largest length of the words `u_j`, `v_j`. For the set `X × Y` with the diagonal action the relation `u_j(x, y) = v_j(x, y)` holds as soon as it holds at `x` and at `y`. This is the form that Alekseev and Thom use in the proof of their Proposition 3.3.

## Attempts

- *A smaller constant, not written out (suggested by pal-scout).* The sets in the proof are melted `J` times, and each time the errors at the bad points are added up. For a family of disjoint sets it seems enough to count the bad points once for the borders: one expects `Σ|∂U_i| ≤ p^J Σ|∂T_i| + C|B|` with a constant `C` that does not depend on `J`. The distance that the sets move would still grow with `J`. Nobody has written this down or checked it, and nothing on this page uses it.
