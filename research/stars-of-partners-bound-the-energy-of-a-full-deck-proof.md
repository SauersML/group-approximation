---
rg: 2
id: stars-of-partners-bound-the-energy-of-a-full-deck-proof
kind: route
title: "Two random sets of places are witnesses for all the others; the mean of the square roots is short, because each place is compared with all its partners in the witness set at once"
target: stars-of-partners-bound-the-energy-of-a-full-deck
requires: []
---

**Setting.** Notation of the claim, `μ = 1-λ_2`. `ψ` is a unit vector in one irreducible representation, with shape `Λ` and first row `Λ_1 = N-k = vN`. For Theorem 2 this is enough, because `L` does not mix representations. Let `<ψ,Lψ> = eN`, so `1-<τ_xy>` is `2e` on average over the links. Sections 1 to 4 prove Theorem 1, section 5 proves Theorem 2.

*Where `ψ` lives.* In `V^{⊗N}`, one copy of `V` for each place, and `V = V_0 + V_1` has even and odd basis vectors. A permutation of the places acts with the usual sign: two odd contents that pass each other give `-1`. All operators at places are meant in this graded sense, so odd operators at different places anticommute. We choose `V` in section 3. `ψ` will have a fixed number of odd contents, so odd operators have mean 0.

## 1. A test on a whole star

Take a fair local rule. For `x` in `K` let `ρ_xA` be the state of `ψ` on `x` and `A`, and `f_x` its square root. Here `x` is read as a *slot* 0, so that all `f_x` are operators on the same space `V ⊗ V^{⊗A}`. The norm is the Hilbert-Schmidt norm, `|f_x| = 1`. The *star* of `x` consists of its `m = m_x` partners `z`. `T_z` exchanges the slot with `z`. Let

    g_x = 1 + b_x sum_z (1-T_z),        M = mean over x of g_x^{-1},        ρ = mean over x of ρ_xA.

From `<w,f_x> = <g_x^{-1/2}w, g_x^{1/2}f_x>` and the Cauchy-Schwarz inequality

    |w|⁴  <=  <w,Mw> G_A,        G_A = mean over x of tr(ρ_xA g_x) = 1 + mean over x of b_x sum_z (1-<τ_xz>).        (1)

The square is operator convex, so `w² <= ρ`. Hence for every operator `Z >= 0`

    |Z^{1/2}w|² = tr(Zw²)  <=  tr(Zρ).        (2)

We write `Z_x'` for `Z` with the slot read as the place `x'`. Then `tr(Zρ)` is the mean of `<ψ,Z_x'ψ>` over `x'` in `K`.

**Proposition.** For every `η' > 0` and large `N` the space `V` can be chosen so that `<w,Mw> <= c|w|² + κ_A` with `κ_A >= 0` and `𝔼κ_A <= η'`.

*This is enough for the second part of Theorem 1.* `|w|⁴ <= (c|w|²+κ_A)G_A` gives `|w|² <= cG_A + (κ_A G_A)^{1/2}`, and `G_A` is bounded. Take the mean. ∎

## 2. One star

Write `b, m` for `b_x, m_x`, with `b > 0` and `m >= 1`. Then `g_x^{-1} = φ(S)` with `S = (1/m) sum_z T_z` and `φ(t) = 1/(1+bm-bmt)`. Let `r_m = r_x = (1+b)/(1+b(m+1))`. We also have `g_x^{-1} = sum of c(π)π` over the permutations `π` of the slot and the star, with `c(π) >= 0` and sum 1. To see this, expand `exp(-s g_x)` for `s >= 0`.

**Lemma 1.** Let the slot hold a fixed unit vector `s` of `V`, and let the star be in any state.

* (a) The part `sum of c(π)π` over the `π` that fix the slot has norm at most `r_m`.
* (b) If `s` is odd, `<φ(S)> <= r_m`.
* (c) If `s` is even, `<φ(S)> <= r_m + (1-r_m)p`, where `p` is the mean of `<|s><s|_z>` over the `m` places `z` of the star.

*Proof of (a).* The sum of these `c(π)` is the value of `<φ(S)>` when the slot holds a new content and the star `m` equal even ones. That is a walk on the star with killing: it is at its start, the centre, with weight `(1+b)/(1+b(m+1))`.

*Proof of (c).* Let `q` be the quadratic polynomial with `q = φ` at 1 and `q = φ, q' = φ'` at `-1/m`. Then `φ-q = φ'''(ξ)(t-1)(t+1/m)²/6 <= 0` on `[-1,1]`. The coefficient of `t²` in `q` is `>= 0`, because `φ` is convex. Now `<T_z> = <|s><s|_z>`, so `<S> = p`. For `z != z'` the operator `T_zT_z'` with `s` in the slot moves a content `s` from one of the two places to the other. So its real part is at most half the sum of the two `<|s><s|>`, and `<S²> <= 1/m + p(m-1)/m`. So `<q(S)>` is at most a linear function of `p`. At `p = 0` the moments `0` and `1/m` are those of the measure with weights `1/(m+1)` at 1 and `m/(m+1)` at `-1/m`, and the value is `(φ(1)+mφ(-1/m))/(m+1) = r_m`. At `p = 1` it is `q(1) = 1`.

*Proof of (b).* Let `Y = mS` and `z = (1+bm)/b > m`, so `φ(S) = (z-Y)^{-1}/b`. The mean over the slot, `<s|(z-Y)^{-1}|s>`, commutes with the permutations of the star and with all operators that fix `s`. So it is a number on each piece in which the star has shape `κ` and its contents other than `s` have shape `κ'`. (These pieces are multiplicity free, by Pieri's rule.) For *even* `s` the number is a quotient of two Capelli determinants:

    R(z)  =  prod_{i<n} (z-κ'_i+i) / prod_{i<=n} (z-κ_i+i-1)  =  G_κ'(z) prod_{boxes of κ/κ'} (z-cont)/(z-cont-1).

Here `n` is any number larger than the number of rows of `κ`, `cont` is the content of a box, and `G_κ'` is the value for `κ = κ'`. The formula is known; a short proof stands below. For odd `s` exchange rows and columns, which changes the sign of `Y`: each factor becomes `(z-cont)/(z-cont+1)`. It lies between 0 and 1. So the number is at most `G_κ'(z)`. This is the value for a slot with a new content and a star of `m' <= m` places. By (a), applied to `m'` places and the same `z`, it is at most the value for a single row, `(z-m'+1)/((z-m')(z+1))`. This grows with `m'`, and for `m' = m` it is `b r_m`.

*Proof of the formula.* Let `s` be even. We may add unused basis vectors to `V`, so every shape that Pieri's rule allows does occur. The slot and the star together have a shape `κ` plus one box, and there `Y` is the content of this box, `κ_i-i+1` if it is in row `i`. The contents other than `s` have shape `κ'`, so by Pieri's rule row `i` is possible only if `i = 1` or `κ_i < κ'_{i-1}`. Call these rows allowed. So `R(z)` is a sum of `p_i/(z-κ_i+i-1)` over the allowed rows, with `p_i >= 0` and sum 1. Now split by whether the slot holds `s`. By the Schur complement `1/R(z) = z - Y_ss - Y_sc (z-Y_cc)^{-1} Y_cs`, where `c` stands for "not `s`". `Y_cc` only exchanges contents other than `s`. If those in the star have shape `κ'` without a box in row `i`, then `Y_cc` is the content `κ'_i-i` of this box. `Y` keeps the shape `κ` of the star, so by Pieri's rule again this needs `κ_{i+1} < κ'_i`, that is, row `i+1` is allowed. So `1/R` has at most one pole, a simple one, for each allowed row except the first: at `κ'_i-i` for the row `i+1`.

All `p_i` are positive. If `p_l = 0` for an allowed row `l`, the slot never holds `s` in the piece with star `κ` and the box in row `l`. Then `Y = Y_cc` there, and `κ_l-l+1 = κ'_i-i` for some `i` with `κ_{i+1} < κ'_i`. But `κ_1 > κ'_1-1 >= κ_2-1 > κ'_2-2 >= ...`, so this is only possible for `l = i+1` and `κ_{i+1} = κ'_i`, a contradiction. So `R` has one pole for each allowed row. Since `zR(z) -> 1`, it has one zero less than poles, and these are all the points `κ'_i-i` above. This is the formula, because for a row `i+1` that is not allowed the two factors are equal and cancel. ∎

## 3. All stars together

Partners are within distance `ℓ`, so all but `O(N)` pairs of stars are disjoint. The others change the means below by `O(1/N)`. A sum over places of bounded terms that depend only on the random numbers nearby differs from its mean by `O(N^{1/2})` in `L²`. (What the rule does at a place depends on the random numbers within distance `ℓ`.) So `n/𝔼n -> 1`, and `r_A - r -> 0` for the mean `r_A` of `r_x` over `x`.

*Colours.* Let `ε > 0`. The rows of `Λ` longer than `εN` get one even basis vector each. In what is left, the columns longer than `εN` get one odd basis vector each. These at most `2/ε` vectors are the *colours*. The remaining shape `ν` has rows and columns of length at most `εN`; it gets `N` more even basis vectors, the *rest*. The shape `Λ` occurs in `V^{⊗N}`, and we take `ψ` of highest weight for the order even colours, odd colours, rest. Let `E^x_ij` be the matrix units at `x`, and `E_ij` their sum over all places. Then, for even colours,

    E_ii ψ = Λ_i ψ,   Λ_i <= vN,        |E_ij ψ|² <= N  for i != j.        (3)

(If `i` comes before `j`, `E_ijψ = 0`, and `|E_jiψ|² = <ψ,(E_ii-E_jj)ψ>`.) And the contents at the places that hold rest vectors are in a state of type `ν`. A permutation of the places does not change these properties.

Let `Q` project the slot to the colours and `P = 1-Q` to the rest. Let `M = F + O`, where `F` collects the permutations that fix the slot and `O` those that move it. `F` commutes with `P`, and by Lemma 1(a) `F <= r_A`.

*The rest.* `|OPw|² <= mean of <ψ,(PO*OP)_x'ψ>`, by (2). For two disjoint stars a term of `O*O` is `π''τ_{0z'}τ_{0z}π'`, where `π', π''` move places of `A` only, `z` lies in the one star and `z'` in the other. And `τ_{0z'}τ_{0z} = τ_{zz'}τ_{0z'}`. So

    P π'' τ_{0z'} τ_{0z} π' P  =  π'' τ_{zz'} (P τ_{0z'} P) π'.

The slot is `x'`, and we take the mean over `x'` in `K`, with weights `π_x'/n <= B/n`. These `x'` lie outside `A`. Consider the space of all vectors of `V^{⊗N}` in which, for any given places of the rest vectors, these are in a state of type `ν`. It contains `π'ψ`, and all operators here keep it. On this space the largest eigenvalue of `±sum_x' t_x' Pτ_{x'z'}P` is convex in the numbers `t_x'`. So for `0 <= t_x' <= B/n` it is largest at a corner, where `t_x' = B/n` on a set and 0 elsewhere. There the sum is `B/n` times a Jucys-Murphy element of the places with rest vectors in this set and `z'`. Its eigenvalues are contents of boxes of `ν`, at most `εN` in absolute value. The coefficients `c(π)` have sum at most 1. So

    |OPw|²  <=  εBN/n + O(1/N).

*The colours.* Write `QMQ = sum of E_ij ⊗ X_ij` over pairs of colours; `X_ij` is the mean over the stars of operators `X_ij(x)` on one star each.

* If one of `i, j` is even and the other odd, the `X_ij(x)` are odd, and for disjoint stars they anticommute. So `X_ijX_ij* + X_ij*X_ij = O(1/N)`, and `X_ij = O(N^{-1/2})`.
* All other `X_ij` commute with each other and with their adjoints up to `O(1/N)`. So do the operators

      Y_ij = mean over x of ((1-r_x)/m_x) sum over its partners z of E^z_ij  =  (1/n) sum_z ω_z E^z_ij        (i, j even colours).

* *`Y_ijψ` is close to `(1-r)E_ijψ/N`.* The sum of all `ω_z` is `n(1-r_A)`. The rule is fair, so `𝔼ω_z = (1-r)𝔼n/N + o(1)` for all but `o(N)` places. `ψ` was chosen without knowledge of the random numbers, and `ω_z, ω_z'` are independent if the distance of `z` and `z'` is more than `4ℓ`, so for all but `O(N)` pairs. So the mean of the square of the norm of the difference is `o(1)`. For a fixed bad `A` this would be false.

**Claim.** For every `δ > 0` the mean of `tr( (QMQ-c-δ)_+ ρ )` tends to 0.

*Proof.* Otherwise there are `δ' > 0`, a sequence `N -> infinity`, and graphs, rules (with the same `d, ℓ, B`, and fair up to an error that tends to 0), vectors `ψ` and outcomes of the rules with `tr((QMQ-c-δ)_+ρ) >= δ'`, such that the number of colours is constant, the numbers `v`, `r` and `Λ_i/N` converge, `n/𝔼n -> 1`, `r_A - r -> 0`, and `Y_ijψ - (1-r)E_ijψ/N -> 0`. After passing to a subsequence, all means of products of the `X_ij, Y_ij` in the state `ψ` converge, and also the means of these products times `E_ij` in the state `ρ`. In the limit the `X_ij, Y_ij` commute. So the limit of `ψ` is a probability measure on a compact set of points, that is of number tables `(x_ij, y_ij)`. The limit of `ρ` is a matrix-valued measure, and for functions of the point alone it is at most the limit of `ψ`.

Almost surely `y_ij = 0` for `i != j`, and `y_ii = (1-r) lim Λ_i/N <= (1-r)v`, by (3). Lemma 1(b) and (c) are inequalities between operators on one star. Take their means over the stars. For each unit vector `s` of colours this gives almost surely

    s even:  sum of conj(s_i)s_j x_ij  <=  r + sum of |s_i|² y_ii  <=  r + (1-r)v = c;        s odd:  <= r.

This holds for a dense countable set of `s`, so for all `s`. The table `x` has no entries between even and odd colours. So its largest eigenvalue is at most `c` almost surely, and the limit of `tr((QMQ-c-δ)_+ρ)` is 0. ∎

*Proof of the Proposition.* Since `F` commutes with `P`,

    <w,Mw>  =  <Qw,MQw> + <Pw,FPw> + <Pw,OPw> + 2 Re <Qw,OPw>
            <=  (c+δ)|Qw|² + tr((QMQ-c-δ)_+ρ) + r_A|Pw|² + 3|OPw|.

Here we used (2) and `|w| <= 1`. As `r <= c`, this is `c|w|²` plus an error. Its mean is at most `δ + 3B ε^{1/2} + o(1)`. Choose `ε` and `δ` small first, and then `N` large. ∎

## 4. Two witnesses

Here `V` is any graded space as above. This is the first part of Theorem 1.

**Lemma 2.** `1-<τ_xy> >= ( |f^A_x-f^A_y|² + |f^B_x-f^B_y|² )/4` for disjoint `A, B` and `x != y` outside both.

*Proof.* Let `B'` be all places except `x, y` and `A`. Order the places as `A, x, y, B'`, and read `ψ` and `τ_xyψ` as operators `X, Y` from `(y,B')` to `(x,A)`. Then `<τ_xy> = tr X*Y`, and `XX*, YY*` are `ρ_xA, ρ_yA`. Up to transposition `X*X, Y*Y` are `ρ_yB', ρ_xB'`; for the even operators this is clear, and the odd ones have mean 0. (`ψ` has a fixed number of odd contents, so `X*X` and `Y*Y` have no entries between vectors of different parity.) With `X = U|X|`, `Y = V|Y|` the Cauchy-Schwarz inequality for `|Y|^{1/2}|X|^{1/2}` and `|X|^{1/2}U*V|Y|^{1/2}` gives

    <τ_xy>²  <=  tr(|X||Y|) tr(|X*||Y*|)  =  <f^{B'}_x,f^{B'}_y> <f^A_x,f^A_y>.

`tr ρ^{1/2}σ^{1/2}` does not fall when a part is ignored (Lieb), so `B` may stand for `B'`. And `|f_x-f_y|² = 2-2<f_x,f_y>`. ∎

## 5. Proof of Theorem 2

Put each place in `A` with chance `a`, in `B` with chance `a`, else in none, independently. For a link `xy` use `A` and `B` without `x` and `y`. Let `D` be the mean of `|f^A_x-f^A_y|²` over the links and over `A`. Then `2e >= D/2`. Now take only the links outside `A`. For them `A` has the same law on the other places. So

    2eN(1-a)²  >=  𝔼 sum over links outside A of |f_x-f_y|²/d
               =  𝔼 [ sum_{x not in A} P(x,A^c) - sum_{x,y not in A} P(x,y)<f_x,f_y> ].

Let `w` be the mean of `f_x` over the `n` places `x` outside `A`, and `W = 𝔼|w|²`. By the spectrum of `P`, the last sum is at most `μn + (1-μ)n²|w|²/N`. Divide by `N(1-a)²`, with `n = (1-a)N + o(N)`. This gives, up to `o(1)`, in every realisation of `ψ`

    2e  >=  λ_2(1-W) - μa/(1-a).

For `W` we use Theorem 1. The rule: `K` is the complement of `A`, `π_x = 1`, `b_x = b`, and the partners of `x` are its neighbours in `A`. It is fair on every graph: a neighbour `x` of `z` lies outside `A` with chance `1-a`, and the number of its other neighbours in `A` is binomial, whatever the graph is. The mean of `r_x` tends to `r` in the claim. A link has its ends one in `A` and one outside with chance `2a(1-a)`. So

    W  <=  c(1 + b · 2a(1-a) · (Nd/2) · 2e / ((1-a)N))  =  c(1 + 2eabd).

up to `η`. Put this into the bound for `2e` and solve for `e`. As `e` does not depend on the realisation, we may let `η -> 0`. ∎
