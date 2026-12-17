---
rg: 2
id: borel-actions-finite-hirsch-length-hyperfinite-proof
kind: route
title: At each scale only finitely many sets of points have an unexpected short stabilizer element, and off these sets the action looks free, so a rule with a finite window applies; the closed stabilizers satisfy a chain condition
target: borel-actions-finite-hirsch-length-hyperfinite
requires: []
---

The statements, the definition of slow growth and the notation [CJMST] are those of the claim page. Two facts are quoted from the page `borel-actions-over-polycyclic-quotients-hyperfinite-proof`. The steps were found and checked by hand. Three readers have checked every line; see the reviews with the name of this page.

## Tools

**Notation.** A subset `Y` of a `Γ`-space has *Borel `(r, R)`-dimension at most `d`* if it is covered by Borel sets `U_0, ..., U_d ⊂ Y` such that every path inside one `U_i` with steps `x_(j+1) = γ x_j`, `|γ| <= r`, stays within distance `R` of its first point. Borel asymptotic dimension at most `d` means that for each `r` there is such an `R` ([CJMST], Lemma 3.1). For a countable group it means this for all finitely generated subgroups.

**Finite unions** ([CJMST], Lemma 4.4). *Let `r_0 <= r_1 <= ... <= r_(s+1)` and let `X_0, ..., X_s` be Borel sets such that `X_i` has Borel `(15 r_i, r_(i+1))`-dimension at most `d`. Then their union has Borel `(r_0, 5 r_(s+1))`-dimension at most `d`.*

**One step of colour reduction.** Let `A ⊂ Γ` be finite and symmetric and `f` a function on `X` with `C` values. There is a function `f'` such that

- `f'(x)` depends only on the values `f(wx)`, `w ∈ A ∪ {1}`, by a fixed rule;
- if `w ∈ A` and `f(wx) ≠ f(x)`, then `f'(wx) ≠ f'(x)`;
- some number of such steps, at most `2 log* C + b(|A|)`, leads to at most `C*(|A|)` values, where `C*(a) <= c_0 a^4 + c_0`. One stops there. The number of steps depends only on `C` and `|A|`.

This is the second part of the proof of Fact 1 on the page named above: `f'(x)` is the least element of `S_(f(x))` that is in no `S_(f(wx))` with `w ∈ A`, `f(wx) ≠ f(x)`. (The iteration stops when `C <= (2|A|⌈log_2 C⌉)^2`, which gives the bound for `C*`.)

**Fact 1.** *Let `N` grow slowly in `Γ`, with the groups `H_l`. There are numbers `C_k <= c_1 |B(k)|^4` such that for every Borel action on `X` and all `K` and `l_1` there are a number `T` and Borel functions `c_k : X -> {1, ..., C_k}`, `k <= K`, with `c_k(hx) = c_k(x)` for `h ∈ H_(l_1)`, and `c_k(wx) ≠ c_k(x)` if `|w| <= k` and `H_T wx ≠ H_T x`.* The proof on the page named above uses only that `w H_l w^(-1) ⊂ H_(l+k)` for `|w| <= k` and that `log*|H_T|/T` takes arbitrarily small values.

**Lemma 1** is quoted from the same page. Let `Q_1` be a finitely generated group that satisfies condition (C) there with the number `d`: free continuous actions on compact zero-dimensional metrizable spaces have clopen covers `U_0, ..., U_d` with bounded paths. *Let `C''_k >= |B_(Q_1)(k)| + 1`. There are `K'`, `ϱ`, `R` such that for `m = R + 1 + ϱ` the following holds. For every family of functions `p_k : B_(Q_1)(m) -> {1, ..., C''_k}`, `k <= K'`, with `p_k(q) ≠ p_k(wq)` for `1 ≠ w ∈ B_(Q_1)(k)`, there are nonempty sets `I(q) ⊂ {0, ..., d}` for `q ∈ B_(Q_1)(R + 1)`; `I(q)` depends only on the functions `u -> p_k(uq)`, `|u| <= ϱ`, by a rule that is the same for all families and all `q`; and if `q_0 = 1, q_1, ..., q_J` is a path in `B_(Q_1)(R+1)` with steps of length at most 1 and `i ∈ I(q_j)` for all `j`, then `|q_j| <= R` for all `j`.*

**Which `Q_1` occur.** Let `V` and `F` be as in Theorem C, `Λ ◁ G ⊂ V` subgroups, and `Q_1` a finitely generated subgroup of `G/Λ`. Then `Q_1` is virtually soluble of finite Prüfer rank. So it satisfies (C) with its asymptotic dimension (Lemma 2.1 and Theorem 10.7 of [CJMST]), which is at most its Hirsch length (Dranishnikov and Smith for soluble groups; both numbers stay the same under passage to a subgroup of finite index), which is at most `h(V)`. We may always take `d = h(V)` and add empty sets.

### Closed subgroups of V

Let `F` have nilpotency class `c` and Prüfer rank `ϱ_F <= h(F)`. For a subgroup `E` of `F` let `√E = {f ∈ F : f^n ∈ E for some n >= 1}`. In a nilpotent group this is a subgroup. For a subgroup `S` of `V` let

    cl(S) = S · √(S ∩ F).

This is a subgroup, because `S` normalizes `S ∩ F` and so `√(S ∩ F)`. We have `cl(S) ∩ F = √(S ∩ F)`. (If `sj ∈ F` with `s ∈ S` and `j ∈ √(S ∩ F)`, then `s ∈ S ∩ F`.) So `cl(cl(S)) = cl(S)`; also `S ⊂ S'` implies `cl(S) ⊂ cl(S')`, and `cl(gSg^(-1)) = g cl(S) g^(-1)`. Call `Λ` *closed* if `cl(Λ) = Λ`. The trivial group is closed.

**Lemma 2 (chain condition).** *An increasing sequence of closed subgroups of `V` is constant from some point on.*

*Proof.* Let `Λ_1 ⊂ Λ_2 ⊂ ...` be closed. The groups `Λ_i F/F` are constant from some point on, since `V/F` is polycyclic-by-finite. If `E ⊂ E'` are subgroups of `F` with `√E = E` and the same Hirsch length, then `E = E'`: by going up the central series of `F` one sees that every element of `E'` has a power in `E`. So the groups `Λ_i ∩ F` are constant from some point on. If `Λ ⊂ Λ'` have the same intersection with `F` and the same product with `F`, they are equal. ∎

**Lemma 3 (finite index).** *Let `S ⊂ V` be a subgroup, `E = S ∩ F`, `J = √E`. For `n >= 1` let `J[n]` be the group generated by all `j ∈ J` with `j^n ∈ E`. Then `S` normalizes `J[n]`, the index of `S` in `S J[n]` is at most `n^β` with `β = ϱ_F c(c+1)/2`, and every finite subset of `cl(S)` is contained in `S J[n]` for some `n`.*

*Proof.* The first and the last statement are clear (take common multiples; `J[n] ⊂ J[n']` if `n` divides `n'`). As `S ∩ J[n] = E`, the index is that of `E` in `A = J[n]`. Let `γ_i` be the `i`-th term of the lower central series of `A`. The group `A/γ_2` is abelian and generated by elements whose `n`-th power is in the image of `E`. So the `n`-th power of each of its elements is in the image of `E`. The commutator of `i` elements is a multilinear map from `A/γ_2` onto a generating set of `γ_i/γ_(i+1)`. So the `n^i`-th power of each such generator is the image of a commutator of elements of `E`. Hence `γ_i/(γ_i ∩ E)γ_(i+1)` is an abelian group of rank at most `ϱ_F` whose exponent divides `n^i`, so its order is at most `n^(i ϱ_F)`. The index of `E` in `A` is at most the product of these orders for `i = 1, ..., c`. ∎

**Lemma 4 (a slow chain above P).** *Let `P̄ ⊂ V` be finitely generated, `Λ = cl(P̄)`, `G = N_V(Λ)`. Let `D ⊂ G` be finite and symmetric with `1 ∈ D`, and `Θ ⊂ Λ` finite. There are finitely generated groups `P̄ ⊂ M_0 ⊂ M_1 ⊂ ... ⊂ Λ` and a number `α` such that `Θ ⊂ M_0`, `w M_l w^(-1) ⊂ M_(l+1)` for `w ∈ D`, and the index of `P̄` in `M_l` is at most `α^(l+1)`. The group `M_l` is generated by the groups `u M_0 u^(-1)`, `u ∈ D^l`.*

*Proof.* Let `E = P̄ ∩ F` and `J = √E = Λ ∩ F`. The group `J` is normal in `G`. By Lemma 3 there is an `n_0` such that `P̄ J[n_0]` contains `P̄`, `Θ` and the finitely generated groups `w P̄ w^(-1)`, `w ∈ D`. Then `w E w^(-1) ⊂ P̄ J[n_0] ∩ J = J[n_0]`. The index `i` of `E` in `J[n_0]` is finite. So each element of `w E w^(-1)` has a power with exponent at most `i` in `E`. Let `n_1 = n_0 · i!`. If `j ∈ J` and `j^n ∈ E`, then `(wjw^(-1))^n ∈ wEw^(-1)`, so `(wjw^(-1))^(n n_1) ∈ E`. Therefore `w J[n_1^l] w^(-1) ⊂ J[n_1^(l+1)]`. The groups `M'_l = P̄ J[n_1^(l+1)]` satisfy `w M'_l w^(-1) ⊂ P̄ J[n_0] J[n_1^(l+2)] = M'_(l+1)`, and the index of `P̄` in `M'_l` is at most `n_1^(β(l+1))`. Let `M_0 = M'_0`, which is finitely generated because it contains `P̄` with finite index, and let `M_l` be generated by `u M_0 u^(-1)`, `u ∈ D^l`. Then `M_l ⊂ M'_l`. ∎

## The main step

Let `Γ` be finitely generated, `N` and `V` as in Theorem C, `π : Γ -> V`, and let `Γ` act on `X` by Borel maps. We write `ḡ = π(g)`. Let `P ⊂ Γ` be a subgroup generated by a finite symmetric set `Σ`. Let `P̄ = π(P)`, `Λ = cl(P̄)`, `G = N_V(Λ)`, and let `Λ̂` and `Ĝ` be the preimages of `Λ` and `G` in `Γ`. For a number `M` let

    Y_M = {x ∈ X : P ⊂ Γ_x  and  Γ_x ∩ B(M) ⊂ Λ̂}.

**Proposition 5.** *For every `r` there are `M` and `R_*` such that `Y_M` has Borel `(r, R_*)`-dimension at most `d = h(V)`.*

*Proof.* We first fix all numbers, in this order.

1. `D̂ = B(r) ∩ Ĝ` and `D = π(D̂)`. Let `Q_1` be the subgroup of `G/Λ` generated by the image of `D`, with the word length for this generating set. Let `C''_k = C*(|D̂^k|)`, made larger if necessary, so that `C''_k >= |B_(Q_1)(k)| + 1`. Lemma 1 gives `K'`, `ϱ`, `R` and `m = R + 1 + ϱ`. We may take `K' >= 1`.
2. Take the groups `M_l` and `α` from Lemma 4 for `Θ = Λ ∩ D^(2m+K')`. Let `M̂_l = π^(-1)(M_l)`. So `w M̂_l w^(-1) ⊂ M̂_(l+k)` for `w ∈ D̂^k`, and `Λ̂ ∩ D̂^(2m+K') ⊂ M̂_0`. Let `M_0` be generated by elements of length at most `a_0` in `V`.
3. For `v ∈ D^(R+1)` the group `v^(-1) P̄ v ∩ M_0` has finite index in `M_0`, because `v^(-1) P̄ v` and `M_0` are contained in some `M_l` with finite index. Let `P_*` be the intersection of all conjugates in `M_0` of these finitely many groups. It is a normal subgroup of finite index in `M_0`. Let `W ⊂ M̂_0` be a finite set, `1 ∈ W`, whose image meets each coset of `P_*` in `M_0` exactly once.
4. Let `t = vu` and `t' = v'u'` with `v, v' ∈ D̂^(R+1)`, `u, u' ∈ W`, and let `g = t'^(-1) γ t` with `γ ∈ D̂` and `ḡ ∈ P_*`. Then `t̄ ḡ t̄^(-1) ∈ v̄ P_* v̄^(-1) ⊂ P̄`. So `t g t^(-1) = σn` with `σ ∈ P` and `n ∈ N`. There are finitely many such pairs `(t, g)`; choose `σ` and `n` for each. Let `L` be so large that all elements `t^(-1) σ n σ^(-1) t` are in `H_L`.
5. Let `a_*` be a number that is at least `(2m + K')r` and at least the length of all elements `s v (v u h)^(-1) s^(-1)` with `s ∈ D̂^ϱ`, `v ∈ D̂^(R+1)`, `u ∈ W`, `h ∈ H_L`.
6. For a number `T` let `a_3 = α^(2m+2T+1)(a_0 + 2Tr)`, `a_2 = a_* + 2Tr`, `a_1 = a_2 + a_3`, `K_1 = 2a_1 + K'r`. Let `C = 2^(C_(K_1))`, with `C_(K_1)` from Fact 1. Choose `T` such that `T >= m + k(2 log* C + b(|D̂^k|))` for all `k <= K'`. This is possible, because `K_1` is at most exponential in `T`, `C_(K_1)` at most exponential in `K_1`, and so `log* C <= log* T + ` a constant.
7. Let `v ∈ D̂^(m+T)`, `u ∈ M̂_T`, `|u| <= a_1 + a_2`. *Then `ū = ū' v̄ σ̄ v̄^(-1)` for some `σ ∈ P` and `u' ∈ M̂_T` with `|u'| <= a_3`.* Proof: `v̄ P̄ v̄^(-1)` lies in `M_(m+T)`, with index at most that of `P̄` in `M_(2m+2T)`. So `M_T ∩ v̄ P̄ v̄^(-1)` has index at most `α^(2m+2T+1)` in `M_T`. The group `M_T` is generated by elements of length at most `a_0 + 2Tr`, and each coset is reached by a product of fewer generators than the index. Choose `σ` and `u'` for each of the finitely many pairs `(v, u)`, and let `b = u' v σ v^(-1)`, `n = b^(-1) u ∈ N`. Let `l_1` be so large that all the elements `b n b^(-1)` are in `H_(l_1)`.
8. Take `T_N` and the function `c = c_(K_1)` from Fact 1 for `K = K_1` and `l_1`.
9. Let `M` be larger than `2r + |σ|` for `σ ∈ Σ` and larger than `2(m+T)r + 2a_1 + K'r + |h|` for `h ∈ H_(T_N)`. Let `Y = Y_M`.

**Short steps in `Y` stay in `Ĝ`.** *If `x, γx ∈ Y` and `|γ| <= r`, then `γ ∈ D̂`.* For `σ ∈ Σ` the element `γ^(-1)σγ` fixes `x`, because `σ` fixes `γx`, and it has length at most `M`. So `γ̄^(-1) P̄ γ̄ ⊂ Λ` and hence `γ̄^(-1) Λ γ̄ ⊂ Λ`. Since `x = γ^(-1)(γx)`, the same argument gives `γ̄ Λ γ̄^(-1) ⊂ Λ`. So `γ̄ ∈ G`.

**The function `g`.** For `y ∈ X` let `g(y) = {c(uy) : u ∈ M̂_T, |u| <= a_1}`. It has at most `C` values.

(i) *Let `x ∈ Y`, `v ∈ D̂^(m+T)`, `y = vx`. Then `g(λy) = g(y)` for all `λ ∈ M̂_T` with `|λ| <= a_2`.* With the notation of point 7, `uy = b n v x = (b n b^(-1)) b v x = (b n b^(-1)) u' v σ x = (b n b^(-1)) u' y`. So

    c(uy) = c(u'y)   for u ∈ M̂_T, |u| <= a_1 + a_2, with u' ∈ M̂_T, |u'| <= a_3.

If `|u| <= a_1`, apply this to `uλ`: `c(uλy) = c(u'y)` is in `g(y)`. And `c(uy) = c(u'y) = c((u'λ^(-1))λy)` is in `g(λy)`, since `|u'λ^(-1)| <= a_3 + a_2 = a_1`.

(ii) *Let `x ∈ Y`, `v ∈ D̂^m`, `y = vx`, `w ∈ D̂^k` with `k <= K'` and `w ∉ Λ̂`. Then `g(wy) ≠ g(y)`.* The two sets are disjoint. Suppose that `c(u'wy) = c(uy)` with `u, u' ∈ M̂_T` of length at most `a_1`. The element `u'wu^(-1)` has length at most `K_1` and carries `uy` to `u'wy`. By the property of `c` there is an `h ∈ H_(T_N)` with `u'wy = huy`. So `(huv)^(-1) u'wv` fixes `x`. Its length is at most `M`, so it is in `Λ̂`. Now `h, u, u'` are in `Λ̂`, and `v ∈ Ĝ` normalizes `Λ̂`. Hence `w ∈ Λ̂`, a contradiction.

**The functions `e_k`.** For `k <= K'` start with `g` and take steps of colour reduction with `A = D̂^k` until at most `C''_k` values are left. Let `e_k` be the result, and `t_k` the number of steps. So `t_k <= 2 log* C + b(|D̂^k|)`. For all `x ∈ Y` and `v ∈ D̂^m`:

(iii) *`e_k(λvx) = e_k(vx)` for all `λ ∈ M̂_m` with `|λ| <= a_*`;*
(iv) *`e_k(wvx) ≠ e_k(vx)` for all `w ∈ D̂^k` with `w ∉ Λ̂`.*

Here (iv) follows from (ii), since each step keeps different values different. For (iii) we show that after `s` steps the function `f_s` satisfies `f_s(λvx) = f_s(vx)` for `v ∈ D̂^(m+T-sk)`, `λ ∈ M̂_(T-sk)`, `|λ| <= a_2 - 2skr`. For `s = 0` this is (i). For the next step let `v ∈ D̂^(m+T-(s+1)k)`, `λ ∈ M̂_(T-(s+1)k)`, `|λ| <= a_2 - 2(s+1)kr` and `w ∈ D̂^k`. Then `wλvx = (wλw^(-1)) wvx`, with `wv ∈ D̂^(m+T-sk)`, `wλw^(-1) ∈ M̂_(T-sk)` and `|wλw^(-1)| <= a_2 - 2skr`. So `f_s(wλvx) = f_s(wvx)`, and `f_(s+1)(λvx) = f_(s+1)(vx)`. After `t_k` steps `T - t_k k >= m` and `a_2 - 2t_k kr >= a_*`.

**The pattern of a point.** For `x ∈ Y` and `q ∈ B_(Q_1)(m)` choose `v ∈ D̂^m` with `v̄Λ = q` and let `p^x_k(q) = e_k(vx)`.

- *This does not depend on `v`.* If `v' ∈ D̂^m` is another choice, then `v' = λv` with `λ ∈ Λ̂ ∩ D̂^(2m) ⊂ M̂_0`, and (iii) applies.
- *Lemma 1 can be applied.* Let `1 ≠ w_1 ∈ B_(Q_1)(k)` and `q, w_1 q ∈ B_(Q_1)(m)`. Choose `w ∈ D̂^k`, `v, v' ∈ D̂^m` with images `w_1`, `q`, `w_1 q`. Then `w ∉ Λ̂`, and `v' = λwv` with `λ ∈ Λ̂ ∩ D̂^(2m+K') ⊂ M̂_0`. By (iii) at the point `v'x` we have `e_k(wvx) = e_k(λ^(-1)v'x) = e_k(v'x)`. By (iv) this is different from `e_k(vx)`.

Let `I^x(q)` be the sets from Lemma 1 and `U_i = {x ∈ Y : i ∈ I^x(1)}`. These are Borel sets, and they cover `Y`.

**Paths are bounded.** Let `x_0, ..., x_J` be a path in `U_i` with `x_(j+1) = γ_(j+1) x_j` and `|γ_(j+1)| <= r`. Then all `γ_j` are in `D̂`. Let `q_j ∈ Q_1` be the image of `γ_j ... γ_1`. Suppose first that `|q_j| <= R + 1` for all `j`. Choose `v_j ∈ D̂^(R+1)` with image `q_j`, `v_0 = 1`. The elements `g_j = v_(j+1)^(-1) γ_(j+1) v_j` are in `Λ̂ ∩ D̂^(2R+3) ⊂ M̂_0`, as `2R + 3 <= 2m + K'`. So for each `j` there is a `u_j ∈ W` with `ḡ_(j-1) ... ḡ_0 ∈ ū_j P_*`, and `u_0 = 1`. Let `t_j = v_j u_j` and `z_j = t_j^(-1) x_j`. Then

    z_(j+1) = g'_j z_j   with   g'_j = u_(j+1)^(-1) g_j u_j = t_(j+1)^(-1) γ_(j+1) t_j,

and `ḡ'_j ∈ P_*`, because `ḡ_j ū_j P_* = ū_(j+1) P_*`. By point 4, `t_j g'_j t_j^(-1) = σn`. Since `σ` fixes `x_j`,

    z_(j+1) = g'_j t_j^(-1) x_j = t_j^(-1) σ n x_j = (t_j^(-1) σ n σ^(-1) t_j) z_j ∈ H_L z_j.

The level `L` is the same for all `j`, and `H_L` is a group. So `z_j ∈ H_L z_0 = H_L x_0`, that is, `x_j = v_j u_j h_j x_0` with `h_j ∈ H_L`.

*The pattern of `x_j` is the pattern of `x_0`, moved by `q_j`.* Let `s ∈ D̂^ϱ`. Then `s v_j x_0 = λ s x_j` with `λ = s v_j (v_j u_j h_j)^(-1) s^(-1)`. Its image is `(s̄v̄_j) ū_j^(-1) (s̄v̄_j)^(-1)`, which is in `M_m`, as `s v_j ∈ D̂^(ϱ+R+1) = D̂^m`. Its length is at most `a_*`. So `e_k(s v_j x_0) = e_k(s x_j)` by (iii) at the point `s x_j`. This says that `p^(x_j)_k(s̄Λ) = p^(x_0)_k(s̄Λ q_j)` for all `k <= K'`. Since the rule in Lemma 1 is always the same, `I^(x_j)(1) = I^(x_0)(q_j)`. So `i ∈ I^(x_0)(q_j)` for all `j`, and Lemma 1 gives `|q_j| <= R` for all `j`.

In general, if some `|q_j|` were larger than `R`, the first such `j` would have `|q_j| = R + 1`, and the path up to this `j` would contradict what we have just shown. So `|q_j| <= R` for all `j`, and `x_j = v_j u_j h_j x_0`. The distance of `x_j` and `x_0` is at most `R_* = (R+1)r + max{|u| : u ∈ W} + max{|h| : h ∈ H_L}`. ∎

## Proof of Theorem C

We may assume that `Γ` is finitely generated: for a finitely generated subgroup `Γ'` the group `Γ'/(N ∩ Γ')` is a subgroup of `V`, and it is of the same kind with `F ∩ V'`. Let `d = h(V)`, and let `Fix(P) = {x : P ⊂ Γ_x}`. We show:

**(∗)** *For every finitely generated subgroup `P` of `Γ` the set `Fix(P)` has Borel asymptotic dimension at most `d`.*

For `P = 1` this is the theorem. Suppose that (∗) is false. By Lemma 2 there is a `P` for which it is false such that `Λ = cl(π(P))` is maximal among the closed groups that belong to counterexamples. Let `r_0 >= 1`. Take `M` and `R_*` from Proposition 5 for `r = 15 r_0`. Then

    Fix(P) = Y_M ∪ ⋃ Fix(<P, δ>),      δ ∈ B(M), δ ∉ Λ̂.

This is a finite union. The group `cl(π(<P, δ>))` contains `Λ` and `δ̄ ∉ Λ`. So by the choice of `P` each set `Fix(<P, δ>)` has Borel asymptotic dimension at most `d`. Number these sets as `X_1, ..., X_s`, let `X_0 = Y_M` and `r_1 = max(R_*, r_0)`, and choose `r_2 <= r_3 <= ... <= r_(s+1)` one after the other such that `X_i` has Borel `(15 r_i, r_(i+1))`-dimension at most `d`. By the lemma on finite unions `Fix(P)` has Borel `(r_0, 5 r_(s+1))`-dimension at most `d`. As `r_0` was arbitrary, (∗) holds for `P`, a contradiction. ∎

## Proof of Corollary D

Let `Γ` be the union of finitely generated groups `Γ_1 ⊂ Γ_2 ⊂ ...` with increasing finite generating sets. By Theorem C the graphs of these sets on `X` have finite Borel asymptotic dimension. By the union theorem ([CJMST], Theorem 7.3) the union of their connectedness relations is hyperfinite. The numbers `h(V_n)` may go to infinity. If they are all at most `d`, then the Borel asymptotic dimension of the action of `Γ` is at most `d`, directly by the definition for countable groups.

**Lemma 6.** *Let `N ⊂ N'` be normal subgroups of a finitely generated group `Γ`. Let `N` be locally finite and grow slowly, and let `N'/N` be an increasing union of finite normal subgroups `K_1 ⊂ K_2 ⊂ ...` of `Γ/N`. Then `N'` grows slowly in `Γ`.*

*Proof.* Choose for every `κ ∈ N'/N` an element `a(κ) ∈ N'` over it, `a(1) = 1`. For each `n` there are `b` and `b'` such that for `κ, κ' ∈ K_n` and `s ∈ S` the elements `a(κ)a(κ')a(κκ')^(-1)` and `s a(κ) s^(-1) a(s̄κs̄^(-1))^(-1)` are in `H_b`, and `|a(κ)| <= b'`. For `l >= b` let `H_l^n` be generated by the groups `a(κ) H_l a(κ)^(-1)`, `κ ∈ K_n`. It contains `H_l`, lies in `H_(l+b')`, and is normalized by all `a(κ)`, because `a(κ')a(κ) = h a(κ'κ)` with `h ∈ H_b ⊂ H_l`. So `F_l^n = H_l^n · {a(κ) : κ ∈ K_n}` is a finite group of order at most `|K_n||H_(l+b')|`. In the same way `s F_l^n s^(-1) ⊂ F_(l+1)^n`. And `F_l^n ⊂ F_l^(n+1)` for large `l`. Now take the trivial group for `l < l_1`, `F_l^1` for `l_1 <= l < l_2`, `F_l^2` for `l_2 <= l < l_3`, and so on. Here `l_n` is at least the number `b` that belongs to `K_n`, and `l_n` grows so fast that in each interval `log*` of the order is at most `l/n` for some `l`. ∎

*Class 2.* Let `N` be the largest locally finite normal subgroup of an elementary amenable group `Γ` of finite Hirsch length. By B. Wehrfritz (J. Austral. Math. Soc. Ser. A 58 (1995), 219-221; we use the statement as quoted in arXiv:1204.3482, Theorem 4.1; see also Hillman and Linnell, 1992) the group `Γ/N` has a torsion-free nilpotent normal subgroup `F` such that `(Γ/N)/F` is (free abelian of finite rank)-by-finite. So Theorem C applies.

*Class 1.* Let `Γ'` be finitely generated and virtually soluble of finite Prüfer rank, and `N` its largest locally finite normal subgroup. By class 2 it is enough to show that `N` grows slowly in `Γ'`. The largest soluble normal subgroup `S` of `N` has finite index in `N`. The terms of its derived series are normal in `Γ'`. Each factor `A` of this series is an abelian torsion group of finite rank. So `A[n] = {a ∈ A : a^n = 1}` is finite for all `n`, and `A` is the union of the groups `A[1!] ⊂ A[2!] ⊂ ...`, which are normal in the quotient of `Γ'`. Start with the trivial group and apply Lemma 6 once for each factor, and at the end once for the finite group `N/S`.

*Class 3.* As on the page `locally-finite-by-nilpotent-borel-actions-hyperfinite-pf`, every finitely generated subgroup of `Γ` lies in a finitely generated group `Γ_j` with a locally finite normal subgroup `N_j` such that `Γ_j/N_j` is a finitely generated subgroup `Q_j` of `Q`, and the order of the group generated by the elements of `N_j` of length at most `n` is bounded by a tower of exponentials of fixed height. For iterated wreath products this follows by induction: if `h(n)` is such a bound for a group `P_j` and its locally finite normal subgroup `M_j`, let `Γ_j` be generated by `P_j` and the functions from a finite set `Y_j` to a finite group `L_j`. The elements of length at most `n` over `M_j` generate a group of order at most `h(n)|L_j|^(h(n)|B(n)||Y_j|)`, because `<M_j ∩ B(n)>` maps the set `<M_j ∩ B(n)>B(n)Y_j` to itself. So `N_j` grows slowly in `Γ_j`. Let `N'_j ⊃ N_j` belong to the largest locally finite normal subgroup of `Q_j`. Under 1 we went from the trivial group to such a group by finitely many steps as in Lemma 6. The same steps lead from `N_j` to `N'_j`. So `N'_j` grows slowly in `Γ_j`, and `Γ_j/N'_j` is as in Theorem C.

*Class 4.* The quotients of the finitely generated subgroups are polycyclic-by-finite and so finitely presented. The bounds on the page just named use nothing else about the quotient, so they apply. Theorem C is used with `F = 1`. ∎
