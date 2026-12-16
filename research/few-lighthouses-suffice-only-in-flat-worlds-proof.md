---
rg: 2
id: few-lighthouses-suffice-only-in-flat-worlds-proof
kind: route
title: "Counting gives the lower bound d and, with Gromov's theorem, leaves the nilpotent groups; there a way that leaves every degenerate direction can be bent at bounded cost so that it ends on any floor, and ways that stay near a degenerate direction end near a thin semialgebraic set. In the Heisenberg group one lighthouse notices only n^3 of the n^4 steps upwards. In a hyperbolic group a lighthouse can guard only boundedly many places at each distance. In the lamplighter group distances count lamps, or do not notice them"
target: few-lighthouses-suffice-only-in-flat-worlds
requires: []
---

`|g|` is the word length, `d(x,y) = |x^{-1}y|`, so `d` is invariant under left multiplication. "Enough for `B(n)`" and `λ(n)` are as on the claim page. Constants `c, C_1, C_2, K, ...` do not depend on `n`.

## 1. Counting

Let `L` be enough for `B(n)`, `|L| = m`; the places of `L` may be anywhere. For `x ∈ B(n)` the number `d(x,l)` lies between `|l|-n` and `|l|+n`, so it has at most `2n+1` values. Places with the same answers lie in a ball of radius `C` around one of them. So

(1)   `β(n) ≤ β(C)·(2n+1)^m`.

If `m ≤ m_0` for infinitely many `n`, then `β(n) ≤ β(C)(2n+1)^{m_0}` for infinitely many `n`, and `G` has a nilpotent subgroup of finite index (Gromov's theorem, in the form of van den Dries and Wilkie, where infinitely many `n` are enough). So `λ(n) → ∞` with the bound `log(β(n)/β(C))/log(2n+1)` if `G` is not virtually nilpotent. If `G` is virtually `Z^d`, then `β(n) ≥ cn^d`, and (1) shows `m ≥ d` for large `n`.

*A fixed set of lighthouses.* Let `L` be a finite set with `m ≥ 1` elements and diameter `Δ` that is enough for `B(n)` for infinitely many `n`. If one knows `d(x,l)` for one `l ∈ L`, there are at most `2Δ+1` values for each of the others. So `β(n) ≤ β(C)(2n+1)(2Δ+1)^{m-1}` for infinitely many `n`. So `G` is virtually nilpotent, as above, and `β(n) ≥ cn^D` with `D`, `N` and `𝔤_i` as in section 3 and Lemma 3 below; the definitions make sense for every virtually nilpotent group (Bass and Guivarc'h). So `D ≤ 1`. If `D = 0`, `G` is finite. If `D = 1`, then `dim 𝔤_1 = 1`, so `𝔤_2 = [𝔤_1,𝔤_1] = 0` and `N ≅ Z`, so `G` is virtually cyclic. *(Second referee.)*

## 2. Flat worlds: d lighthouses are enough

Let `Λ = Z^d` be a subgroup of finite index in `G`; we may take it normal. If `d = 0`, `G` is finite and no lighthouse is needed for `C ≥` the diameter. Let `d ≥ 1`, and write `Λ` additively, `Λ ⊂ R^d`.

**The norm.** `Λ` acts from the left on the Cayley graph `Y`, freely and with a finite quotient graph `Q`. A directed closed way in `Q` from the image of 1 lifts to a way from 1 to a point `a ∈ Λ`. As `Λ` is abelian, `a = τ(way)`, where `τ: H_1(Q) → Λ` is a homomorphism. Let `𝒞` be the finite set of directed simple closed ways in `Q` (a street walked forth and back is allowed as one of them, with `τ = 0`), and `|c|` the length of `c`. For `v ∈ R^d` let

`‖v‖ = min{ Σ_c t_c|c| : t_c ≥ 0, Σ_c t_cτ(c) = v }`.

This is a norm: every `a ∈ Λ` is a sum of values `τ(c)`, `𝒞` is closed under reversal, and `|v|_2 ≤ ‖v‖·max|τ(c)|_2` for the Euclidean norm `|·|_2`. Its unit ball is the convex hull of the points `τ(c)/|c|`, a polytope.

**`‖a‖ ≤ |a| ≤ ‖a‖ + C_1` for `a ∈ Λ`.** A shortest way from 1 to `a` gives a closed way in `Q`, which falls into simple closed ways; this is the first inequality. For the second take a minimum with at most `d` numbers `t_c > 0`. Walk in `Q` along a closed way of length at most `2|Q|` that visits all vertices, and at a vertex of each `c` with `t_c > 0` insert `⌊t_c⌋` rounds along `c`. This way has length at most `‖a‖ + 2|Q|`, and its lift ends at a point of `Λ` at bounded distance from `a`.

**The lighthouses.** The norm is a maximum of finitely many linear functions, `‖v‖ = max_i f_i(v)`, where each `f_i` is larger than all others somewhere, and the `f_i` span the dual space. Take `d` linearly independent ones, `f_1, ..., f_d`. For `i ≤ d` choose `y_i ∈ R^d` with `f_i(y_i) ≥ f_j(y_i) + 4` for all `j ≠ i`. If `‖v‖ ≤ 2`, then `|f_j(v)| ≤ 2` for all `j`, so `f_i(v+y_i) ≥ f_j(v+y_i)`, and

`‖v + y_i‖ = f_i(v) + f_i(y_i)`.

Let `l_i ∈ Λ` be a point next to `-ny_i`. Every place `x ∈ B(n)` has distance at most `C_2` from some `a ∈ Λ`, and `‖a‖ ≤ n + C_2 ≤ 2n` for large `n`. So with `v = a/n`

`d(x, l_i) = ‖a - l_i‖ + O(1) = ‖a + ny_i‖ + O(1) = f_i(a) + nf_i(y_i) + O(1)`.

If `x, x' ∈ B(n)` have the same distances to `l_1, ..., l_d`, the corresponding `a, a'` satisfy `|f_i(a - a')| ≤ C_3` for `i ≤ d`. So `‖a-a'‖ ≤ C_4` and `d(x,x') ≤ C_0`. The `l_i` lie in `B(A_1n)` for a number `A_1`. With section 1 this proves part 1 of Theorem 1.

*Example.* In `Z²` with the usual streets `(-n,-n)` and `(-n,n)` are enough, with error 0: they give `x_1+x_2` and `x_1-x_2`.

## 3. Nilpotent groups: notation

Let `G` be virtually nilpotent, but not virtually abelian. `G` has a torsion-free nilpotent normal subgroup `N` of finite index. It is not abelian; let `s ≥ 2` be its class, so `γ_s(N) ≠ 1 = γ_{s+1}(N)`. Let `𝔫` be the Lie algebra of the Malcev completion of `N`, `𝔫^{(i)}` its lower central series, and

`𝔤 = 𝔤_1 ⊕ ... ⊕ 𝔤_s`,  `𝔤_i = 𝔫^{(i)}/𝔫^{(i+1)}`,

the graded Lie algebra. It is generated by `𝔤_1`. Write `V = 𝔤_1`, `T = 𝔤_{s-1}`, `U = 𝔤_s = 𝔫^{(s)}` (so `T = V` if `s = 2`), and let `ω: V × T → U` be the bracket; its values span `U`. The images of `γ_i(N)` in `𝔤_i` are lattices. For `n ∈ N` let `n̄ ∈ V` be the image of `log n`. For `t ∈ γ_{s-1}(N)` with image `t̄ ∈ T` we have `ntn^{-1} = exp(ω(n̄,t̄))·t`, because all longer brackets vanish.

`γ_s(N)` is central in `N` and normal in `G`. So `G` acts on `U` by conjugation through the finite group `G/N`, and we choose a Euclidean norm on `U` that is invariant under this action. For `w ∈ γ_s(N)` let `‖w‖` be the norm of `log w`.

Fix a finite set `R_0 ∋ 1` with `G = NR_0`, and a finite set `T_0 ⊂ γ_{s-1}(N)` whose images are a basis of `T`. For each `g ∈ G` fix a shortest word `s_1...s_r`. Its prefixes are `u_p = n_pf_p` with `n_p ∈ N`, `f_p ∈ R_0`, `n_0 = f_0 = 1`. Then `n_p^{-1}n_{p+1} = f_ps_{p+1}f_{p+1}^{-1}` lies in a finite set. Let `H_p = n̄_p ∈ V`, the *shadow* of the way. So `H_0 = 0`, and the steps of the shadow are bounded. We extend `H` linearly to `[0,r]`.

For `J ≥ 1` call `g` *`J`-stiff* if there is a linear function `φ` on `U` with `|φ| = 1` and `|φ(ω(H_p, t̄))| < J` for all `p` and all `t ∈ T_0`.

## 4. A way that is not stiff can be bent

**Lemma 1.** There is a number `K` such that for all `J ≥ 1`, all `g ∈ G` that are not `J`-stiff, and all `w ∈ γ_s(N)` with `‖w‖ ≤ J`: `|gw| ≤ |g| + K`.

*Proof.* `gw = (gwg^{-1})g`, and `gwg^{-1}` is an element of `γ_s(N)` with the same norm. So it is enough to show `|wg| ≤ |g| + K` for all these `w`.

*Which floors are in reach.* Let `X = {ω(H_p - H_q, t̄) : 0 ≤ p, q ≤ r, t ∈ T_0} ⊂ U`. This finite set is symmetric, and `q = 0` is allowed. As `g` is not stiff, `max_X φ ≥ J` for every `φ` with `|φ| = 1`. So the convex hull of `X` contains the ball of radius `J`. Let `k = dim U`, and choose `x_1, ..., x_k ∈ X` with the largest `|det(x_1,...,x_k)|`; it is not 0. By Cramer's rule every element of `X` has the form `Σc_ix_i` with `|c_i| ≤ 1`, and so has every element of the convex hull. In particular `log w = Σ_i c_ix_i` with `|c_i| ≤ 1`. Changing the roles of `p` and `q` we may assume `0 ≤ c_i ≤ 1`. Let `x_i = ω(H_{p_i} - H_{q_i}, t̄_i)`.

*A part of the shadow.* Let `e = dim V`. Claim: there are at most `2e` disjoint intervals in the interval between `q_i` and `p_i` such that the sum of the increments of `H` over them is `c_i` times the increment over the whole interval. The coordinates of `H` give `e` signed measures with bounded densities, so `2e` positive measures (positive and negative parts). By a theorem of Stromquist and Woodall (*Sets on which several measures agree*, J. Math. Anal. Appl. 108 (1985)), for `m ≥ 2` finite measures without atoms on a circle and `0 ≤ c ≤ 1` there is a union of at most `m-1` arcs that has the share `c` of each of the measures. Cut the circle open at one point; this makes at most `m` intervals. We round the ends of the intervals to whole numbers. This changes the sum by a bounded amount.

*Insertions.* Let `t ∈ T_0^{±1}`. If one inserts a word for `f_p^{-1}tf_p` after the prefix `u_p`, the product `g` becomes `u_p f_p^{-1}tf_p u_p^{-1}·g = n_ptn_p^{-1}·g = exp(ω(H_p,t̄))·t·g`. If one inserts at several places `p_1 ≤ p_2 ≤ ...`, the factors `n_{p_j}t_jn_{p_j}^{-1}` stand in this order in front of `g`. For each `i` and each of the at most `2e` intervals `[q,p]` insert `t_i` at one end and `t_i^{-1}` at the other end, with signs so that `ω(H_p - H_q, t̄_i)` is the contribution (or its negative, if `p_i < q_i`). The product of all factors is

`exp(Σ_i c_ix_i + O(1))·b = w·w'·b`,

where `b` is the product of the inserted `t`'s in some order. There are at most `4ek` of them, and each `t_i` occurs as often as `t_i^{-1}`. If `s ≥ 3`, then `γ_{s-1}(N)` is abelian, because `[γ_{s-1}(N), γ_{s-1}(N)] ⊂ γ_{2s-2}(N) = 1`, so `b = 1`. If `s = 2`, then `b ∈ [N,N] = γ_2(N)`. So `b` is one of finitely many elements of `γ_s(N)`, and `w' ∈ γ_s(N)` has bounded norm, so it is one of finitely many elements, too. The word with the insertions has length at most `|g| + C_5`, and it represents `ww'bg`. So `|wg| = |(w'b)^{-1}ww'bg| ≤ |g| + C_5 + C_6`. ∎

## 5. Stiff ways reach only a thin set

For `0 ≠ φ ∈ U*` let `V_φ = {v ∈ V : φ(ω(v,T)) = 0}`, and let `𝔠_φ` be the graded subalgebra of `𝔤` that is generated by `V_φ`. `V_φ ≠ V`, because the values of `ω` span `U`.

**Lemma 2.** `E = ⋃_{φ≠0} 𝔠_φ` is a semialgebraic subset of `𝔤` of dimension smaller than `dim 𝔤`.

*Proof.* `E` is semialgebraic by Tarski and Seidenberg. Let `𝔠_{φ,j} = 𝔠_φ ∩ 𝔤_j`. So `𝔠_{φ,1} = V_φ` and `𝔠_{φ,j+1} = [V_φ, 𝔠_{φ,j}]`. Two remarks.

(a) *`φ([r,y]) = 0` for `r ∈ 𝔠_{φ,j}` and `y ∈ 𝔤_{s-j}`, `1 ≤ j ≤ s-1`.* For `j = 1` this is the definition of `V_φ`. For `j > 1` we may take `r = [v,r']` with `v ∈ V_φ`, `r' ∈ 𝔠_{φ,j-1}`. Then `[r,y] = [v,[r',y]] - [r',[v,y]]`, and `φ` vanishes on the first term by the case `j = 1` and on the second one by induction.

(b) *`φ` vanishes on `𝔠_{φ,s}`*, because `𝔠_{φ,s} ⊂ [V_φ, 𝔤_{s-1}]`.

Divide `U* ∖ 0` into finitely many smooth semialgebraic manifolds `M` on which the dimensions of all `𝔠_{φ,j}` are constant. Then `V_φ`, as the kernel of a matrix of constant rank that is linear in `φ`, and the spaces `𝔠_{φ,j}`, as images of matrices of constant rank, depend smoothly on `φ ∈ M`. So `P_M = {(φ,g) : φ ∈ M, g ∈ 𝔠_φ}` is a smooth manifold. We show that the map `P_M → 𝔤`, `(φ,g) ↦ g`, has no regular point. By Sard's theorem its image then has measure 0, and a semialgebraic set of measure 0 has smaller dimension.

Let `(φ_u, g_u)` be a smooth curve in `P_M`, let a dot be the derivative at `u = 0`, and write `φ = φ_0`, `g = g_0`. Let `g_{u,s} ∈ 𝔠_{φ_u,s}` be the component of `g_u` in `U`. By (b) `φ_u(g_{u,s}) = 0` for all `u`, so

(2)   `φ̇(g_s) + φ(ġ_s) = 0`.

*`φ̇` vanishes on `𝔠_{φ,s}`.* Let `v_1, ..., v_s ∈ V_φ`. Extend them to smooth curves `v_i(u) ∈ V_{φ_u}`. By (b) `φ_u([v_1(u),[v_2(u),...,v_s(u)]]) = 0`. We differentiate. In the term with `v̇_i`, `i ≥ 2`, the outermost entry is `v_1 ∈ V_φ`, so `φ` vanishes on it. The term with `v̇_1` is `φ([v̇_1, r])` with `r = [v_2,...,v_s] ∈ 𝔠_{φ,s-1}`, and it vanishes by (a) with `j = s-1`. So `φ̇([v_1,[v_2,...,v_s]]) = 0`, and these brackets span `𝔠_{φ,s}`.

So `φ̇(g_s) = 0`, and (2) gives `φ(ġ_s) = 0`. All tangent vectors `ġ` in the image of the derivative at `(φ,g)` lie in the hyperplane `φ(ġ_s) = 0` of `𝔤`. ∎

**Lemma 3.** Let `D = Σ i·dim 𝔤_i`. There are `α > 0` and `C_7` such that for `1 ≤ J ≤ R` at most `C_7 R^D (J/R)^α` elements of `B(R)` are `J`-stiff.

*Proof.* Let `g ∈ B(R)` be `J`-stiff with the function `φ`, `r = |g| ≤ R`, `η = J/R ≤ 1`.

*The shadow is near some `V_{φ'}`.* The points `P_p = H_p/R` lie in a fixed ball of `V`, and `|φ(ω(P_p,t̄))| ≤ η` for `t ∈ T_0`. Choose `e = dim V` of these points, `v_1, ..., v_e` (repetitions are allowed), such that every `P_p` has the form `Σc_iv_i` with `|c_i| ≤ 1`; this is possible, again by a largest determinant in the span of the `P_p`. On the compact semialgebraic set of all `(φ,v_1,...,v_e)` with `|φ| = 1` and `v_i` in the ball consider the function `F = max_{i,t}|φ(ω(v_i,t̄))|`. By the inequality of Łojasiewicz the distance to its (non-empty) zero set is at most `C_8F^α` for some `0 < α ≤ 1`. So there is a `φ'` with `|φ'| = 1` such that all `v_i`, and then all `P_p`, have distance at most `C_9η^α` from `V_{φ'}`.

*The end of the way.* Choose subspaces `W_i ⊂ 𝔫^{(i)}` with `𝔫^{(i)} = W_i ⊕ 𝔫^{(i+1)}`; this identifies the vector spaces `𝔫` and `𝔤`. Let `h_j = n_{j-1}^{-1}n_j`, so `n_r = h_1...h_r`, and let `h̄_j = H_j - H_{j-1}` be the image of `log h_j` in `V`. The logarithm of the product is a sum of brackets `[log h_{j_1},[...,log h_{j_i}]]` with `i ≤ s` and `j_1, ..., j_i ≤ r`, with bounded coefficients that depend only on the order of the indices. In the component `W_i` brackets with more than `i` entries give nothing, those with fewer than `i` entries give together `O(R^{i-1})`, and those with exactly `i` entries depend only on the `h̄_j` and are the same as in `𝔤`. So

(3)   `(log n_r)_i = (log(exp h̄_1·...·exp h̄_r))_i + O(R^{i-1})`,

where the product on the right is taken in the group `exp 𝔤`. The right side is the end of the horizontal way in `exp 𝔤` over the piecewise linear way `H`. Its component of degree `i` is a polynomial in the iterated integrals of `H`, homogeneous of degree `i` if a `j`-fold integral has degree `j`.

Let `H'` be the orthogonal projection of `H` to `V_{φ'}`, and `δ = H - H'`. So `|δ| ≤ C_9Rη^α`, and `H`, `H'`, `δ` have bounded speed. In a `j`-fold iterated integral write `dH = dH' + dδ` in each place, one place after the other. A term with a `dδ` contains the inner integral of `dδ` between the two neighbouring variables, which is a difference of two values of `δ`. So this term is at most `C_10·Rη^α·R^{j-1}`. All `j`-fold integrals are `O(R^j)`. So the ends over `H` and over `H'` differ in degree `i` by at most `C_11R^iη^α`. The end over `H'` lies in `exp 𝔠_{φ'}`, because all steps of `H'` lie in `V_{φ'}`.

For `x ∈ 𝔤` let `x/R` be the element with components `x_i/R^i`. We have shown: `(log n_r)/R` has distance at most `C_12η^α` from the bounded set `E_0 = E ∩ {|x_i| ≤ C_13}`. (The error in (3) is `O(1/R)` after division, and `1/R ≤ η ≤ η^α`.)

*Counting.* Let `F_0` be a compact fundamental domain for `N` in its Malcev completion. For `n ∈ N` with `|n| ≤ C_14R` the set `(log(nF_0))/R` lies within `O(1/R)` of `(log n)/R`. These sets are disjoint up to measure 0, and each has the volume `c/R^D`. So the number of possible `n_r` is at most `C_15R^D` times the volume of the `C_16η^α`-neighbourhood of `E_0`. `E_0` is a bounded semialgebraic set of dimension at most `dim 𝔤 - 1`, so its `ρ`-neighbourhood has volume at most `C_17ρ` for `ρ ≤ C_16` (see Yomdin and Comte, *Tame geometry with application in smooth analysis*, Lecture Notes in Math. 1834). As `g = n_rf_r` with `f_r ∈ R_0`, this proves the lemma. ∎

## 6. Nilpotent groups: the end of the proof

*The order of choice.* First take a whole number `K` as in Lemma 1, and `α ≤ 1` and `C_7` from Lemma 3. They depend only on the group and the generators. Fix `w_0 ∈ γ_s(N)`, `w_0 ≠ 1`; it has infinite order. Then choose `c > 0` with `c(1+α)·log(K+1) < α`. Now let `C ≥ 0` and `A ≥ 1`, and let `n` be large, depending on all this. Let `L ⊂ B(An)` be enough for `B(n)`, `|L| = m`, and let

`q = (K+1)^m·β(C)`,  `W = {w_0^j : 0 ≤ j ≤ q}`,  `J = max(1, q‖w_0‖)`.

Suppose `m ≤ c log n`. We derive a contradiction.

*A place from which all ways can be bent.* By Bass and Guivarc'h `|N ∩ B(n/2)| ≥ c_1n^D`. For `l ∈ L` and `w ∈ W` the map `x ↦ l^{-1}xw` is injective, and for `x ∈ N ∩ B(n/2)` its value lies in `B(R)` with `R = (A+1)n`, if `q|w_0| ≤ n/2`. By Lemma 3 there are at most

`m(q+1)·C_7R^D(J/R)^α ≤ C_18·m·q^{1+α}·n^{D-α}`

places `x ∈ N ∩ B(n/2)` such that `l^{-1}xw` is `J`-stiff for some `l ∈ L`, `w ∈ W`. As `q ≤ β(C)·n^{c·log(K+1)}`, this is smaller than `c_1n^D` for large `n`, and also `q|w_0| ≤ n/2` and `J ≤ R`. So there is an `x ∈ N ∩ B(n/2)` for which no `l^{-1}xw` is `J`-stiff.

*The lighthouses do not see the floors.* Let `w, w' ∈ W` and `l ∈ L`. Then `w^{-1}w' = w_0^j` with `|j| ≤ q`, so its norm is at most `J`, and by Lemma 1

`d(l,xw') = |l^{-1}xw·w^{-1}w'| ≤ |l^{-1}xw| + K = d(l,xw) + K`.

So for each `l` the numbers `d(l,xw)`, `w ∈ W`, take at most `K+1` values. The `q+1` places `xw` have at most `(K+1)^m` different answers. So more than `β(C)` of them have the same answers, and two of these have a distance larger than `C`. All `xw` lie in `B(n)`. So `L` is not enough. This contradiction shows `λ(n) ≥ c log n` for large `n`, where `c` does not depend on `C` and `A`. Part 2 of Theorem 1 is proved. ∎

**Lighthouses anywhere, in special cases.** *(Found by the second referee.)* Let `e = dim V`. Suppose that there are finitely many subspaces `V_1, ..., V_a ≠ V` and a `c_0 > 0` with

(4)   `max_{t ∈ T_0}|φ(ω(v,t̄))| ≥ c_0·min_i dist(v,V_i)` for `|φ| = 1`, `v ∈ V`.

Then `λ(n) ≥ c log n` for large `n`, wherever the lighthouses stand. Condition (4) holds

- if `dim U = 1`, that is, if `γ_s(N)` has rank 1: `φ` is unique up to the sign, and `v ↦ (φ(ω(v,t̄)))_t` is linear with the kernel `V_φ`; take `V_1 = V_φ`. Examples are the Heisenberg groups of all dimensions, also times `Z^k`, and the Engel group;
- if `V_φ = 0` for all `φ ≠ 0`, with `V_1 = 0`, by compactness;
- for direct products of groups of the same class with (4): if `φ = (φ_1,φ_2)` has norm 1, one part has norm at least `1/√2`; use the subspaces `V_i^{(1)} ⊕ V^{(2)}` and `V^{(1)} ⊕ V_i^{(2)}`. If the classes are different, only the factor with the larger class matters.

*Proof.* If `g = n_rf_r` is `J`-stiff, then `H_r` has distance less than `J/c_0` from some `V_i`. Let `g = l^{-1}xw` with `x ∈ N`, `w ∈ γ_s(N)`, and `l^{-1} = n'f'` with `n' ∈ N`, `f' ∈ R_0`. Then `H_r = n̄' + θ(x̄) + O(1)`, where `θ` is the action of `f'` on `V` by conjugation, one of finitely many invertible linear maps. So `x̄` has distance at most `C_19J` from one of `a` affine subspaces of `V` that depend only on `l`, not on `w`, and have codimensions `e_i ≥ 1`. As `|x̄| = O(n)` and `1 ≤ J ≤ n`, there are at most `C_20 Σ_i J^{e_i}n^{e-e_i} ≤ aC_20Jn^{e-1}` such `x̄`. For each of them there are at most `C_21n^{D-e}` places `x ∈ N ∩ B(n/2)`, because two of them differ by an element of `B(n)` in the kernel of `N → V`. For all `l ∈ L` together these are at most `mC_22Jn^{D-1}` places, which is less than `c_1n^D` for large `n`, if `m ≤ c log n` with `c·log(K+1) < 1`. So again there is an `x` for which no `l^{-1}xw`, `w ∈ W`, is `J`-stiff. The second half of the proof above did not use where the lighthouses stand. ∎

## 7. The Heisenberg group

We write the elements as triples of whole numbers with `(x,y,z)(x',y',z') = (x+x', y+y', z+z'+xy')`, `a = (1,0,0)`, `b = (0,1,0)`, `ζ = (0,0,1)`. A letter `a^{±1}` at the end of a word changes `x` by `±1`, a letter `b^{±1}` changes `y` by `±1` and `z` by `±x`. So `|z| ≤ n²` for `(x,y,z) ∈ B(n)`. Let `Z_r(x,y) = {z : |(x,y,z)| ≤ r}`.

**Lemma 4.** `Z_r(x,y)` is empty or an interval of whole numbers that contains `0` and `xy`.

*Proof.* If one exchanges two neighbouring letters of a word, `x` and `y` do not change, and `z` changes by `0` or `±1`. Take a word of length at most `r` for `(x,y,z)`. By such exchanges bring all letters `a^{±1}` to the front. The new word gives `(x,y,xy)`. So all whole numbers between `z` and `xy` are in `Z_r(x,y)`. If all letters `b^{±1}` are brought to the front, the result is `(x,y,0)`. ∎

**Lemma 5.** Let `p ≥ 1`, `y^+ = max(y,0)`.

1. If `z` lies between `0` and `py`, then `|(p,y,z)| = p + |y|`.
2. If `z ≥ py^+` and `k = ⌈(z - py^+)/p⌉` satisfies `|y| + k ≤ p`, then `|(p,y,z)| = p + |y| + 2k`.

*Proof.* Every word for `(p,y,z)` has length at least `p+|y|`, and its length has the parity of `p+y`. The word `a^pb^y` and Lemma 4 give part 1. For part 2 we show that for `|y|+k ≤ p` the largest element of `Z_{p+|y|+2k}(p,y)` is `p(y^+ + k)`; with Lemma 4 this is enough. It is attained by `b^{-k}a^pb^{y+k}` for `y ≥ 0` and by `b^{y-k}a^pb^k` for `y < 0`. Now take any word of length at most `p+|y|+2k` for `(p,y,z)`. Let it contain `p+i` letters `a` and `i` letters `a^{-1}`, `y^+ + j` letters `b` and `y^- + j` letters `b^{-1}`, where `y^- = max(-y,0)`. So `i + j ≤ k`. On the way the first coordinate takes values between `-e` and `p+e'`, where `e, e' ≥ 0` are chosen smallest. Then `e + e' ≤ i`, because all these detours need steps back. So

`z ≤ (y^+ + j)(p + e') + (y^- + j)e ≤ p(y^+ + j) + (|y| + j)i ≤ p(y^+ + j + i) ≤ p(y^+ + k)`,

where the third step uses `|y| + j ≤ p`. ∎

**The lower bound.** Let `L` be enough for `B(n)`, `|L| = m`, and let the places of `L` be anywhere. Say that `l` *notices the step* from `x` to `xζ` if `x, xζ ∈ B(n)` and `d(l,x) ≠ d(l,xζ)`.

*One lighthouse notices at most `36n³` steps.* Fix a vertical line `{xζ^j : j ∈ Z}`. By Lemma 4 the set `I` of all `j` with `xζ^j ∈ B(n)` is an interval, and for `f(j) = d(l,xζ^j) = |l^{-1}xζ^j|` all sets `{f ≤ r}` are intervals. So `f` first does not increase and then does not decrease. On `I` two values of `f` differ by at most `2n`. So `f` changes at most `4n` times on `I`. At most `(2n+1)² ≤ 9n²` vertical lines meet `B(n)`.

*Many steps must be noticed.* Let `q = ⌊C⌋² + 1`. As `|z| ≤ |(x,y,z)|²`, we have `d(x,xζ^q) = |ζ^q| > C`. So if `x, xζ^q ∈ B(n)`, some `l ∈ L` has different distances to them, and it notices one of the `q` steps between them. A line with `|I|` places in `B(n)` contains at least `(|I|-q)/q` disjoint pieces of this kind. So at least `β(n)/q - 9n²` steps are noticed. Hence `36n³m ≥ β(n)/q - 9n²`. As `β(n) ≥ c_1n⁴`, this gives `m ≥ cn/q ≥ cn/(C+1)²` for large `n`.

*A remark for other nilpotent groups.* Let `N` be as in section 3, let `w_0 ∈ γ_s(N)` have infinite order, and suppose that for some generating set of `N` all sets `{j : |gw_0^j| ≤ r}` are intervals. Then the same count gives, for this generating set, `λ(n) ≥ cn^{s-1}` for large `n`, with a `c > 0` that depends on `C`, wherever the lighthouses stand: one lighthouse notices at most `C'n^{D-s}·n` steps in the direction `w_0`, because about `n^{D-s}` lines meet `B(n)`, and there are about `n^D` steps. The condition holds for the Heisenberg groups of all dimensions with the usual generators `a_i, b_i`, also times `Z^k`: an exchange of neighbouring letters changes the last coordinate by `0` or `±1`, and the sorted word depends only on the image in the abelianization. *(Second referee.)*

**The upper bound.** Let `n ≥ 11`. We give `11n+2` lighthouses in `B(20n)` whose distances determine every `g = (x,y,z) ∈ B(n)`. Remember `|x|, |y| ≤ n`, `|z| ≤ n²`.

*Two for `x` and `y`.* Let `l^{-1} = (10n, 10n, 50n²)`. Then `l^{-1}g = (10n+x, 10n+y, 50n²+z+10ny)`. The third coordinate lies between `39n²` and `61n²`, and the product of the first two is at least `81n²`. By part 1 of Lemma 5 `d(l,g) = 20n + x + y`. In the same way `l'^{-1} = (10n, -10n, -50n²)` gives `d(l',g) = 20n + x - y`. So we know `x` and `y`. By Lemma 5 `|l| = |l'| = 20n`.

*`11n` for `z`.* For `i = 0, 1, ..., 11n-1` let `l_i^{-1} = (10n, 0, 12n² - i)`. Then `l_i^{-1}g = (p, y, 12n² - i + z + 10ny)` with `p = 10n + x`, `9n ≤ p ≤ 11n`. Let

`u = 12n² + z + 10ny - py^+`.

Since `10ny - py^+` is `-xy` for `y ≥ 0` and `10ny` for `y < 0`, we have `n² ≤ u ≤ 14n²`, so `u - i ≥ 0`. The number `k_i = ⌈(u-i)/p⌉` is at most `2n`, so `|y| + k_i ≤ 3n ≤ p`, and part 2 of Lemma 5 gives `d(l_i,g) = p + |y| + 2k_i`. We know `x` and `y`, so we know `p` and all `k_i`. Now `Σ_{i=0}^{p-1}⌈(u-i)/p⌉ = u`. So we know `u`, and with it `z`. By Lemma 5 `|l_i| ≤ 10n + 2(2n) ≤ 20n`.

*Fewer with an error `C`.* Let `h = ⌊C/4⌋` and `σ = h² + 1`. Take `l`, `l'`, and `l_i` only for the multiples `i` of `σ` from 0 to the first one that is at least `11n`. For large `n` they lie in `B(20n)`, and `u - i ≥ 0` is still true. We know `k_0 = ⌈u/p⌉`. Let `i*` be the smallest `i` with `u - i ≤ (k_0-1)p`; so `1 ≤ i* ≤ p ≤ 11n`. The first multiple of `σ` with `k_i < k_0` is the first one that is at least `i*`. So we know `u = (k_0-1)p + i*` up to `σ - 1 = h²`. Two places with the same answers have the same `x` and `y`, and their third coordinates differ by some `j ≤ h²`. The word `a^hb^ha^{-h}b^{-h}` gives `ζ^{h²}`, so by Lemma 4 `|ζ^j| ≤ 4h ≤ C`. So `λ(n) ≤ 11n/σ + 4`, and `σ ≥ (C+1)²/41`, because `C + 1 < 4h + 5` and `(4h+5)² ≤ (4²+5²)(h²+1)`. ∎

## 8. Hyperbolic groups

*(Found by the first referee.)*

**Free groups, as a warm-up.** Let `G` be free with the generators `a, b`, `M = ⌊C/2⌋ + 1`, `n > M`, and let `L` be enough for `B(n)`. For `y` with `|y| = n - M` let the *twig* of `y` be the set of all places whose shortest way to 1 goes through `y`. Suppose that no lighthouse lies in the twig of `y`. Take two reduced words `yu` and `yu'` with `|u| = |u'| = M` whose first letters after `y` are different. Every way from a lighthouse to them goes through `y`, so `d(l,yu) = d(l,y) + M = d(l,yu')` for all `l ∈ L`. But `d(yu,yu') = 2M > C`, a contradiction. So each of the `4·3^{n-M-1}` twigs contains a lighthouse, and the twigs are disjoint.

**The general case.** Let `G` be hyperbolic and not virtually cyclic. Let `δ ≥ 1` be a whole number such that in every geodesic triangle each vertex of the graph on one side has distance at most `δ` from a vertex on one of the other sides. Let `S(k)` be the sphere of radius `k`. By Coornaert there are `h > 0` and `c_1 ≥ 1` with `c_1^{-1}e^{hk} ≤ β(k) ≤ c_1e^{hk}`. The same is true for `|S(k)|`, with another constant `c_2`: for a suitable fixed `j` the union of the spheres of radius `k+1, ..., k+j` has at least `c e^{hk}` places, and `|S(k+i)| ≤ |S(k)|·|S(i)|`.

Let `L` be enough for `B(n)`. Fix `M ≥ 1`, to be chosen later, and let `n > M`. For `y ∈ S(n-M)` let `U_y = {z ∈ S(n) : d(y,z) = M}`. Every `z ∈ S(n)` lies in some `U_y`. Say that `l ∈ L` *guards* `y` if for some `z ∈ U_y` some shortest way from `l` to `z` does not meet the ball `B(y,δ)` around `y`.

*Behind an unguarded place there is little.* Suppose that no `l ∈ L` guards `y`. For `z = yu ∈ U_y` and `l ∈ L` every shortest way from `l` to `z` meets `B(y,δ)`. So

`d(l,z) = d(l,y) + min_{|g| ≤ δ}( F_l(g) + |g^{-1}u| )`,  where `F_l(g) = d(l,yg) - d(l,y)`.

`F_l` is a function from `B(δ)` to the whole numbers between `-δ` and `δ`; there are at most `b = (2δ+1)^{β(δ)}` such functions. As `|u| = M` and `F_l(1) = 0`, the minimum lies between `M - 2δ` and `M`. So the answers of all lighthouses for `z ∈ U_y` depend only on at most `b` numbers, each with at most `2δ+1` values. Places with the same answers have distance at most `C`. So

`|U_y| ≤ Q = β(C)·(2δ+1)^b`,

and `Q` does not depend on `M`.

*Many places are guarded.* Let `Y ⊂ S(n-M)` be the set of the guarded places. Then

`|S(n)| ≤ Q·|S(n-M)| + β(M)·|Y|`.

As `|S(n-M)| ≤ c_2²e^{-hM}|S(n)|`, we can fix `M` such that the first term on the right is at most `|S(n)|/2` for all `n > M`. So `|Y| ≥ |S(n)|/(2β(M))`.

*One lighthouse guards few places.* Fix a shortest way from 1 to `l`. Let `l` guard `y ∈ S(n-M)`, with `z` as in the definition and a shortest way from `l` to `z` that does not meet `B(y,δ)`. As `|y| + d(y,z) = |z|`, there is a shortest way from 1 to `z` through `y`. In the triangle of these three ways `y` has distance at most `δ` from a place `y'` on the fixed way from 1 to `l`, and `| |y'| - (n-M) | ≤ δ`. So there are at most `2δ+1` possible `y'`, and at most `(2δ+1)β(δ)` possible `y`.

So `|L| ≥ |Y|/((2δ+1)β(δ)) ≥ cβ(n)`. The places of `L` could be anywhere. ∎

## 9. The lamplighter group

*(Found by the first referee.)*

The elements are pairs `(f,k)`, where `f ⊂ Z` is a finite set (the lamps that are on) and `k ∈ Z` the place of the walker; `1 = (∅,0)`. Let `f Δ g` be the symmetric difference.

**Part 1: generators `t, a`.** Here `t` takes `(f,k)` to `(f,k+1)`, and `a` takes it to `(f Δ {k}, k)`. So

(5)   `d((g,j),(f,k)) = |f Δ g| + ` the length of a shortest walk in `Z` from `j` to `k` that visits all points of `f Δ g`.

If `(f,k) ∈ B(n)`, then `f ⊂ [-n,n]` and `|k| ≤ n`. For `D ⊂ [-n,n]` let `l_D = (D ∪ {n+1,-n-1}, n+1)`. The walk from `n+1` to `k` must visit `-n-1`, and it passes all points between. So

`d(l_D,(f,k)) = |f Δ D| + 2 + 3(n+1) + k`.

In the same way `l' = ({n+1,-n-1}, -n-1)` gives `d(l',(f,k)) = |f| + 2 + 3(n+1) - k`. The lighthouses `l_∅` and `l'` together tell `|f|` and `k`. Now `|f Δ D| = |f| + |D| - 2|f ∩ D|`. So `l_D` tells `|f ∩ D|`, the number of lamps in `D` that are on. By Lindström and by Cantor and Mills there are, for a set with `N` elements, `(2+o(1))N/log_2 N` subsets `D` such that the numbers `|f ∩ D|` determine every subset `f`. With `N = 2n+1` we get `O(n/log n)` lighthouses that are enough with error 0. By (5) `|l_D| ≤ |D| + 2 + 3(n+1) ≤ 5n+6 ≤ 11n`, and `|l'| ≤ 3n+5`.

On the other hand `β(n)` grows exponentially, so section 1 gives `λ(n) ≥ cn/log n` for large `n`, for every `C`.

**Part 2: generators `t, ta`.** Now it is better to think of the lamps as standing on the streets of `Z`: lamp `i` on the street between `i-1` and `i`. Then `t` and `ta` both go from `k` to `k+1`, and `ta` switches the lamp `k+1` on this street; the inverses go back and do the same. So `d((g,j),(f,k))` is the length of a shortest walk in `Z` from `j` to `k` that uses every street whose lamp is in `f Δ g`.

Let `M = ⌊C/2⌋ + 1`, `n > M`, and let `L` be enough for `B(n)`. For `σ ⊂ {1, ..., n-M}` let `x_σ = (σ, n)` and `x'_σ = (σ ∪ {n-M+1}, n)`. Both lie in `S(n)`. To go from `x_σ` to `x'_σ` one must walk from `n` to `n-M` and back, so `d(x_σ,x'_σ) = 2M > C`. So some `l = (g,j) ∈ L` has different distances to them. We show that `g ∩ (-∞,n-M] = σ`. If not, there is a lamp `i ≤ n-M` in `g Δ σ`. For both places the walk from `j` must use the street of `i` and end at `n`. So it uses in any case all streets between `n-M` and `n`, also that of the lamp `n-M+1`. All other conditions on the walk are the same for `x_σ` and `x'_σ`. So the two distances are equal, a contradiction.

So every one of the `2^{n-M}` sets `σ` needs a lighthouse of its own, wherever it stands.

*The size of the ball.* Let `(f,k) ∈ B(n)`, and let the walk from 0 to `k` stay in `[-p,q]`, `p, q ≥ 0`, both ends being reached. If it reaches `-p` first, its length is at least `2p + q + (q-k)`. With `v = q - k ≥ 0` we have `q ≤ n - 2p - v`, and there are at most `2^{p+q}` sets `f`. The sum of `2^{p+q}` over all `p, v ≥ 0` and `q ≤ n-2p-v` is at most `Σ_{p,v} 2^{n-p-v+1} = 2^{n+3}`. The other order gives the same number. So `β(n) ≤ 2^{n+4}`. ∎

## 10. A check by computer

The program `research/artifacts/ga-tarski/heisenberg_lighthouses.py` lists the 194,581 places of the ball of radius 26 of the Heisenberg group, by going from neighbour to neighbour, without Lemmas 4 and 5. All 1,405 vertical lines meet the ball in an interval, and the distance to 1 along each line first falls and then rises. Lemma 5 is right for all places in this ball to which it applies: 41,626 for part 1 and 11,104 for part 2. For `r = 24` there are about `0.71·r³` places `x ∈ B(r)` with `|x| ≠ |xζ|`; this includes the steps that leave the ball, without them it is about `0.63·r³`. And `β(r)` is about `0.43·r⁴`. The proof does not use this.
