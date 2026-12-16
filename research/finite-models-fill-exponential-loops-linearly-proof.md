---
rg: 2
id: finite-models-fill-exponential-loops-linearly-proof
kind: route
title: Conjugate the almost commuting permutation by b step by step and repair it after each step
target: finite-models-can-fill-exponential-loops-linearly
requires: [kazhdan-almost-commutants-repair-linearly]
---

Notation as in the claim. Words act from the left. `beta` is the ring automorphism of `R = Z[x,y]` with `beta(x) = y`, `beta(y) = x + y^2`; its inverse sends `y` to `x` and `x` to `y - x^2`.

**0. The two groups are finitely presented and residually finite.** For the matrices, `N = EL_k(R)` is the quotient of the Steinberg group `St_k(R)` by `K_2(k,R)`. `St_k(R)` is finitely presented for `k >= 4`, since `R` is a finitely presented ring (Krstic and McCool, *Presenting GL_n(k<T>)*, J. Pure Appl. Algebra 141, 1999, Theorem 3, as quoted by Ershov and Jaikin-Zapirain, https://arxiv.org/abs/0809.4095, 6.1). `R` has Krull dimension 3, so its stable rank is at most 4 (Bass), and `K_2(k,R) -> K_2(R)` is injective for `k >= 6` (Suslin and Tulenbaev, *Stabilization theorem for the Milnor K_2-functor*, 1976). We take `k >= 7` to be on the safe side with the normalization of the stable rank. `K_2(R) = K_2(Z)` since `Z` is regular (Quillen), and this group has two elements (Milnor). So `N` is the quotient of a finitely presented group by a finite group, and it is finitely presented. The elements `e_ij(1), e_ij(x), e_ij(y)` generate it, because `e_ij(fg) = [e_il(f), e_lj(g)]` for different `i,j,l`. It is residually finite, because the finite quotient rings of `R` separate its points.

A semidirect product of a finitely generated residually finite group `N` with a free group `F` of finite rank is residually finite. For an element outside `N` use finite quotients of `F`. For `1 != g in N` there is a characteristic subgroup `K` of finite index in `N` with `g` not in `K`; a subgroup `F_0` of finite index, normal in `F`, acts trivially on `N/K`; and `g` survives in the finite group `(N/K)` semidirect `(F/F_0)`.

**1. The area.** Let `S` be the given set of generators of `N`. Consider a van Kampen diagram for `w_n`. The letter `t` occurs only in the relators `[t,s]`, two times in each. So the cells of type `[t,s]` form strips that cross the edges with the letter `t`. The word `w_n = t (b^n a b^-n) t^-1 (b^n a^-1 b^-n)` has exactly two such edges, so a strip leads from one to the other. Each of its two sides is a path whose label is a word `v` in the letters of `S`, of length equal to the number `l` of cells of the strip. One of the sides leads from the end point of the first edge `t` to the end point of the edge `t^-1` that lies on the same side; between these points the boundary word reads `b^n a b^-n`. So `v = b^n a b^-n = phi^n(a)` in `G`, and so in `N`. The diagram has at least `l` cells.

*Matrices.* `phi^n(a) = e_12(f_n)` with `f_n = beta^n(x)`. We have `f_0 = x`, `f_1 = y` and `f_(n+2) = beta^n(x + y^2) = f_n + f_(n+1)^2`. So the degree of `f_n` is `2^(n-1)` for `n >= 1`. The entries of the generators have degree at most 1, so the entries of a product of `l` generators have degree at most `l`. So `l >= 2^(n-1)`.

*Translations.* `phi^n(a_1) = p_n a_1 + q_n a_2` with `p_0 = 1`, `p_1 = 2` and `p_(n+1) = 3 p_n - p_(n-1)`, since the matrix has trace 3 and determinant 1. The sequence increases, so `p_(n+1) >= 2 p_n` and `p_n >= 2^n`. So `l >= 2^n`.

**2. The upper bound for the matrices.** `N = <S | R_0>` with a finite set `R_0`, and `N` has property (T). Fix permutations of a finite set `X` with `m` points for the letters of `G`, and let `e` be the largest `d(r)` for the relators `r`. We use `gr(V)` and `P(V)` of `kazhdan-almost-commutants-repair-linearly` for `N = <S | R_0>`, and its constant `C_0`. The set `B` of points moved by an element of `R_0` has at most `|R_0| e m` points. Write `phi(s)` as a word of length at most 5 in the letters of `S`: `phi(e_ij(x)) = e_ij(y)` and `phi(e_ij(y)) = e_ij(x) [e_il(y), e_lj(y)]`. Let `L = 5`.

*Conjugation by `b`.* Let `V` be a bijection between two subsets of `X`, and `V' = b^-1 V b`. Then

(a) `P(V') <= |S| (L P(V) + 4 e m)`.

Indeed `gr(V') = {(b^-1 z, b^-1 Vz)}`, where `z` runs over the domain of `V`. For `s in S` let `u = phi(s)`. The permutations `s b^-1` and `b^-1 u` differ at most at `em` points, because `b s b^-1 u^-1` is a relator. So `s gr(V') = {(s b^-1 z, s b^-1 Vz)}` and `{(b^-1 u z, b^-1 u Vz)}` are the images of `gr(V)` under two maps that differ at most at `2em` points of `gr(V)`, and the symmetric difference of these images has at most `4em` points. The second set is the image of `u gr(V)` under the permutation `b^-1 x b^-1` of `X x X`, and `gr(V')` is the image of `gr(V)`. So `|gr(V') triangle s gr(V')| <= |gr(V) triangle u gr(V)| + 4em`, and the first term is at most `L P(V)`, since each of the at most `L` letters of `u` contributes at most `P(V)`.

*The sequence.* Let `V_0 = t`. Since `d([t,s]) <= e`, `P(V_0) <= 2|S| e m`. Let `V_(j+1)` be the bijection between two subsets of `X` that part 1 of the repair claim gives for `b^-1 V_j b`. Then `P(V_j) <= C_0 |B| <= C_0 |R_0| e m` for `j >= 1`. Put `C_1 = max(2|S|, C_0 |R_0|)`, so `P(V_j) <= C_1 e m` for all `j >= 0`. By (a)

`|gr(b^-1 V_j b) triangle gr(V_(j+1))| <= C_0 P(b^-1 V_j b) <= C_0 |S| (L C_1 + 4) e m =: C_2 e m`.

Conjugation by a power of `b` is a permutation of `X x X`. So the distances add up: for `T = b^-n t b^n`

`|gr(T) triangle gr(V_n)| <= n C_2 e m`.

*The end.* It follows that `P(T) <= sum over s of (2 |gr(T) triangle gr(V_n)| + |gr(V_n) triangle s gr(V_n)|) <= 2 |S| n C_2 e m + C_1 e m`. The word `w_n` is conjugate by `b^n` to `[T, a]`, and `a` is a letter of `S`. So `d(w_n) = d([T,a]) <= P(T)/m <= (2|S| C_2 n + C_1) e`. This proves the upper bound in 2.

**3. The lower bound for the matrices.** Let `n >= 1` and `M >= n`. Let `Y = SL_k(F_2)`, `X = Y x {0, ..., M}`, and call `Y x {j}` the level `j`.

*Evaluations.* Let `ev_0, ..., ev_M` be ring homomorphisms from `R` to `F_2` with `ev_(j+1) beta = ev_j`. They exist: a homomorphism is a point `(ev(x), ev(y))` of `F_2^2`, and `ev -> ev beta` is the bijection `(c,d) -> (d, c + d)`, which permutes the three points different from `(0,0)` in a cycle `(1,0) -> (0,1) -> (1,1) -> (1,0)`. We take these points. Then `ev_j(x) = 1` for two of any three consecutive `j`. By the choice of `ev_0` we can arrange that `ev_j(x) = 1` for at least `2n/3` of the `n` values `j = M+1-n, ..., M`.

*The letters.* `s in S` maps `(z,j)` to `(ev_j(s) z, j)`. The letter `t` maps `(z,j)` to `(z c, j)` with `c = e_12(1)`. The letter `b` maps `(z,j)` to `(z,j+1)` for `j < M`, and `(z,M)` to `(pi z, 0)`, with a permutation `pi` of `Y` that is chosen now. The left multiplication `h` by `e_12(1)` and the right multiplication `t` by `c` are two permutations of `Y` of order two without fixed points. The order of `Y` is divisible by 6. So the group of permutations of three objects acts freely on `Y`, and as all permutations of order two without fixed points are conjugate, we can arrange that one of its transpositions acts as `t`, and that another one is `pi h pi^-1` for some `pi`. Then `t` times `pi h pi^-1` has order 3 and no fixed points, and the same holds for its square, the commutator `[t, pi h pi^-1]`.

*The errors.* The relators `R_0` and `[t,s]` hold exactly. The relator `b s b^-1 = phi(s)` holds on the levels `j+1 >= 1`, since `ev_(j+1)(phi(s)) = ev_j(s)`. So `e <= 1/(M+1)`.

*The word.* Let `j < n`. The permutation `b^-n` maps `(z,j)` to `(pi^-1 z, l)` with `l = M+1+j-n`. So `b^n a b^-n` acts on the level `j` by `pi ev_l(a) pi^-1`, where `ev_l(a) = e_12(ev_l(x))` acts by multiplication from the left. If `ev_l(x) = 1`, this is `pi h pi^-1`, and `w_n` moves all points of the level `j`. This happens for at least `2n/3` values of `j`. So `d(w_n) >= (2n/3)/(M+1) >= (2n/3) e`, and `e > 0` since `w_n` is trivial in `G`. So `A(w_n) >= 2n/3`.

**4. The translations.** Let `M >= p_n`, `h = 2M` and `X = (Z/h)^2`. Let `a_1, a_2` be the translations by the basis vectors and let `b` be the multiplication by the matrix of `phi`, which has determinant 1. The relators without `t` hold exactly. Let `t` fix all points whose first coordinate is one of `0, ..., M-1`, and let it add `(0,1)` to all other points. Then `t` commutes with `a_2`. It commutes with `a_1` except at the points with first coordinate `M-1` or `h-1`. So `e = 2/h`. The permutation `b^n a_1 b^-n` is the translation by `(p_n, q_n)`. Since `p_n <= M`, there are exactly `2 p_n` values of the first coordinate for which this translation leads from one half to the other, and exactly there it does not commute with `t`. So `d(w_n) = 2 p_n / h = p_n e`, and `A(w_n) >= p_n >= 2^n`. QED
