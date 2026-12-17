---
rg: 2
id: one-sided-rate-for-the-hyperfinite-factor-proof
kind: route
title: "Split a long word into balanced groups of bounded size: Dickson's lemma does not see how badly the word is mixed"
target: one-sided-rate-for-the-hyperfinite-factor
requires: []
---

`T` is ergodic on `(X,μ)`. Logarithms have base 2. *Universal* means: bounded by a function of the named numbers only, not depending on `T`, `p` or any choice.

## 1. Codes

A *code* is a finite set `Q` with `2^n` elements, a map `π: X -> Q` whose fibres all have measure `2^(-n)`, and an injective map `σ` from a subset `Def` of `Q` to `Q`, without cycles, such that `π(Tx) = σ(π(x))` whenever `π(x)` is in `Def`. The maximal chains of `σ` are the *columns* of `Q`; so `Q \ Def` is the set of their tops. The *defect* `δ(Q)` is the measure of `π^(-1)(Q \ Def)`, so `2^n δ(Q)` is the number of columns, and `δ(Q) >= 2^(-n)`.

A code `Q'` *extends* `Q` if `Q' = Q x F` with `F = {0,1}^(n'-n)`, `π` is the first coordinate of `π'`, and `σ'(a,f) = (σ(a), f)` for `a` in `Def`, `f` in `F`. So if `π(x)` is in `Def`, then `x` and `Tx` have the same coordinate in `F`.

Let `C` be the set of columns of `Q`, `h_c` the height of `c`, and `B` the set of the `x` such that `π(x)` is the bottom of a column `c(x)`. `T` maps the fibre of `a` in `Def` onto the fibre of `σ(a)`, up to null sets. So `T` maps tops to bottoms, and `Sx = T^(h_c(x)) x` is the first return map to `B`; it is ergodic. We call `c(b)` the *letter* of `b` in `B`. Every letter has measure `2^(-n)`, and `μ(B) = δ(Q)`. For a partition `P` the *name* of `b` is the sequence of the atoms of `P` that contain `b, Tb, ..., T^(h_c(b)-1) b`.

**Proposition 1 (one stage).** *There is a universal function `U(n,d,j)` such that the following holds. Let `Q` be a code with `2^n` elements, `P` a partition with at most `2^j` atoms, and `L_0 >= 1`. There are `L >= L_0` and codes `Q = Q_0, Q_1, ..., Q_L`, each extending the one before, such that for `1 <= d <= L`*

1. *`log |Q_d| <= U(n,d,j)`;*
2. *`2^(-d) δ(Q) <= δ(Q_d) <= 3·2^(-d) δ(Q)`;*
3. *outside a set of measure at most `2·2^(-d) δ(Q)` the atom of `P` that contains `x` is a function of `π_d(x)`;*
4. *if `Q_L = Q x F`, then for all `f` in `F` outside a fraction of at most `2^(3-j)`, the set `Q x {f}` lies in one column of `Q_L`.*

## 2. Kinds and roles

This section only uses `C`, the heights `h_c`, and the number of atoms of `P`. We define finite sets `𝒦_0 ⊂ 𝒦_1 ⊂ ...` of *kinds*. Each kind is a finite set of *roles*. A role has a *content*: a word of letters in `C`, of length `1, 2, 4, ...`, and for each letter either a possible name or the sign `?`. Let `Λ_d` be the disjoint union of all kinds in `𝒦_d`.

- `𝒦_0` consists of the kind `κ_*`, whose roles are the letters `c` in `C`, and for every `c` a kind with one single role `c'` (*free* letter). The content of `c` and of `c'` is the letter `c`, with the name `?`.
- Let `𝒦_d` be given. Let `Π_(d+1)` be the set of all sequences of roles in `Λ_d` with total length exactly `2^(d+1)`, together with a possible name for each letter in them. This is a finite set. A finite multiset `m` on `Π_(d+1)` is *balanced* if for every kind `κ` in `𝒦_d` all roles of `κ` occur in `m` equally often, `k_m(κ)` times, counted over all places in all sequences of `m`. If `m <= m'` are balanced, so is `m' - m`. By Dickson's lemma there are only finitely many minimal nonzero balanced multisets, and every balanced multiset is a sum of minimal ones. For each minimal `m` we add a new kind `κ_m`; its roles are the elements of `m`, counted with multiplicity; the content of a role is the whole word, now with the names.

There are finitely many possibilities for `C` and the `h_c`, since `Σ h_c = 2^n`. So the numbers and sizes of all these sets are bounded by a function of `n, d, j`. We choose integers `n = n_0 <= n_1 <= n_2 <= ...`: let `n_(d+1)` be the least integer that is at least `n_d`, for `d = 0` also at least `n + j`, and satisfies (2.1) for all possible `C` and `h_c` with this `n`. So `n_d` is a function of `n, d, j` alone.

    2^(-n_(d+1)) · 2^(d+1) · 2^n · Σ_m |m|  <=  2^(-d-1) 2^(-n)      (sum over the minimal m of level d+1).        (2.1)

## 3. Labels

Let `s = |C|`. By the ergodic theorem for `S` choose `L >= L_0` so large that for `q = 2^L`, outside a small part of `B`, every letter occurs at least `(1 - 2^(-j)) q/s` times among the letters of `b, Sb, ..., S^(q-1) b`. By Rokhlin's lemma there is a set `F_0` in `B` with `F_0, SF_0, ..., S^(q-1) F_0` disjoint, such that the rest `E_0` of `B` has measure at most `2^(-n-L) δ(Q)`. So the columns over `E_0` have measure at most `2^(-L) δ(Q)`, also when `F_0` is replaced by `S^i F_0`; and since `F_0` may be replaced by a `S^i F_0`, `i < q`, we may assume that the exceptional `b` in `F_0` are at most the fraction `2^(-j)` of `F_0`. The sets `w = {b, Sb, ..., S^(q-1) b}`, `b` in `F_0`, are the *long words*. A *dyadic interval* of `w` is a set `{S^i b: k 2^e <= i < (k+1) 2^e}`.

For `0 <= d <= L` we construct a partition of `B` into *blocks*, and a role in `Λ_d` for each block, its *label*. The points of `E_0` are blocks of length 1 with a free label, for all `d`. The other blocks are dyadic intervals of long words with length at most `2^d`. The following is true:

- **(a)** The content of the label is the true word of letters; the names in it, where they are not `?`, are the true names.
- **(b)** In every long word all roles of the same kind in `𝒦_d` occur equally often. So the set of the first points of the blocks with the label `λ` has the same measure `p_d(κ)` for all roles `λ` of `κ`.
- **(c)** `p_d(κ)` is a multiple of `2^(-n_d)` for `d >= 1`, and `p_0(κ)` is a multiple of `2^(-n_1)`.
- **(d)** For `d >= 1` the columns over all blocks that are shorter than `2^d` have together measure at most `2·2^(-d) δ(Q)`.

*Depth 0.* Let every letter occur at least `g` times in `w`, `g` maximal. For each `c` the first `g` places with the letter `c` get the label `c`, the others get `c'`. Then we change the labels of the `i`-th place of *all* `c` from `c` to `c'`, for a set of pairs `(w,i)` of measure less than `2^(-n_1)`, such that `p_0(κ_*)` becomes a multiple of `2^(-n_1)`. As every letter has measure `2^(-n)`, the free kinds have all the same measure `2^(-n) - p_0(κ_*)`.

*From `d` to `d+1 <= L`.* A dyadic interval of length `2^(d+1)` of a long word `w` is a union of blocks. The sequence of their labels, together with the true names, is an element of `Π_(d+1)`. By (b) the multiset of these elements, for all such intervals of `w`, is balanced. We write it as a sum of minimal ones, by a rule that depends only on the labelled word. So every interval becomes a new block with a role in some `κ_m`, and (b) holds for the new kinds. Now we take back a part: for every `m` we choose a set of copies of `m` in the long words, of measure less than `2^(-n_(d+1))`, such that `p_(d+1)(κ_m)` becomes a multiple of `2^(-n_(d+1))`; the intervals in these copies are divided again into their old blocks with their old labels. Since each `m` is balanced, (b) stays true for the old kinds, and

    p_(d+1)(κ)  =  p_d(κ) - Σ_m k_m(κ) p_(d+1)(κ_m)      for κ in 𝒦_d.                             (3.1)

So (c) holds. Blocks shorter than `2^(d+1)` are in `E_0` or in copies that were taken back. A copy of `m` has `|m|` intervals with `2^(d+1)` letters, and a column has at most `2^n` points. So (d) follows from (2.1), as `2^(-n) <= δ(Q)`.

**(3.2)** *A block of length `2^L` is a whole long word, and its kind has only one role.* For `d+1 = L` the multiset of `w` has one element, so it is minimal itself.

## 4. The codes of the stage

For `1 <= d <= L` let `Q_d` be the set of all `(κ, i, λ, t)` with `κ` in `𝒦_d`, `1 <= i <= 2^(n_d) p_d(κ)`, a role `λ` of `κ`, and `0 <= t < ` the sum of the heights of the letters of `λ`. Since the blocks fill `B`, `|Q_d| = 2^(n_d)`. Let `σ_d(κ,i,λ,t) = (κ,i,λ,t+1)`, where this makes sense. So the columns correspond to blocks. The set of all elements with given `(κ,i)` is a *component* of `Q_d`.

*`Q_(d+1)` is `Q_d x F`.* A component of kind `κ_m` in `Q_(d+1)` consists of blocks of depth `d`. As `m` is balanced, we can group them into components of depth `d`, `k_m(κ)` for each `κ` in `𝒦_d`; we do it by a fixed rule. A component whose kind is in `𝒦_d` is one component of depth `d`. By (3.1) `Q_(d+1)` contains `2^(n_(d+1)) p_d(κ)` components of depth `d` and kind `κ`, that is `|F|` times as many as `Q_d`, for `F = {0,1}^(n_(d+1) - n_d)`. We choose a bijection of them with the pairs of a component of `Q_d` of the kind `κ` and an `f` in `F`. This gives `Q_(d+1) = Q_d x F`. Inside of a block of depth `d` the coordinate `f` is constant, so `σ_(d+1)` extends `σ_d` as required.

*`Q_1` is `Q x F`.* In the same way `Q_1` consists of `2^(n_1) p_0(κ_*)` groups of kind `κ_*`, each of which contains every letter once, and, for every `c`, of the same number `2^(n_1) (2^(-n) - p_0(κ_*))` of free letters `c'`. We group the free letters too, one of each `c`. So there are `2^(n_1 - n)` groups, each a copy of `Q`, the union of the columns.

*The maps.* For every role `λ` of `κ` in `𝒦_L` divide the set of the first points of the blocks with the label `λ` into `2^(n_L) p_L(κ)` sets of measure `2^(-n_L)`, numbered by `i`. This defines `π_L: X -> Q_L`. Let `π_d` be the composition of `π_L` with the projection to `Q_d`. The projection commutes with `σ`, so all `Q_d` are codes. For `d = 0` we get the old `π`, by (a). By construction the label of the block of depth `d` that contains `x` is the third coordinate of `π_d(x)`.

*Proof of Proposition 1.* 1. `log |Q_d| = n_d`. 2. `δ(Q_d)` is the measure of the set of the first points of the blocks of depth `d`. Blocks have length at most `2^d`; this gives the lower bound. Blocks of length `2^d` contribute at most `2^(-d) μ(B)`, the shorter ones at most `2·2^(-d) δ(Q)` by (d). 3. Every block of length at least 2 has names in its label, and they are true by (a). For the blocks of length 1 use (d). 4. The sets `Q x {f}` are the groups in `Q_1`, distributed over `Q_L`. Consider one of kind `κ_*` in a component of `Q_L` that contains a block of length `2^L`. By (3.2) this component is one column; and groups are contained in components. The others are free, or they lie in components with only shorter blocks. The latter have a fraction of at most `2·2^(-L) δ(Q)`. The free ones have the fraction `1 - 2^n p_0(κ_*)`. By the choice of `L` and `F_0`, before the change of labels it is at most `3·2^(-j)`, and the change adds at most `2^(n - n_1) <= 2^(-j)`. We may take `L_0 >= j`. ∎

## 5. All stages, and the universal rate

Let `P_1, P_2, ...` be increasing partitions, `P_j` with at most `2^j` atoms, that generate the measurable sets, and let `p` be a union of atoms of `P_1`. Let `Q^(1)` be the code with one point; so `n^(1) = 0`, `δ_1 = 1`. Apply Proposition 1 for `j = 1, 2, ...` to `Q^(j)` and `P_j`, with some `L_j >= max(j+1, n^(j))`, and let `Q^(j+1)` be the last code of stage `j`. Write `2^(n^(j))` for its size and `δ_j` for its defect, and `n_(j,d)` for `log` of the size of the code of depth `d` in stage `j`.

*Error.* Let `e(j,d)` be the larger one of the defect of this code and the measure of the set where the code does not determine whether `x` is in `p`. Then `e(j,d) <= 3·2^(-d) δ_j`. For `d >= 1` this is Proposition 1. For `d = 0`, `j >= 2`, the second number is at most `2·2^(-L_(j-1)) δ_(j-1) <= 2 δ_j`; for `d = 0`, `j = 1` use `e <= 1 = δ_1`.

*Size.* Put `t = 2^d/δ_j`. We bound `n_(j,d+1)` by a universal function `G(t)`. We have `d <= log t`. For `j >= 2` `δ_j <= 3·2^(-L_(j-1))`, so `j, n^(j-1), L_(j-1)` are at most `log 3t`. Let `U*(x)` be the maximum of `U` over all arguments at most `x`. Then `n^(j) <= U*(log 3t)`, and `n_(j,d+1) <= U*( U*(log 3t) + log 3t + 1 ) =: G(t)`. For `j = 1` this is true too, as `n^(1) = 0`.

So for `n_(j,d) <= n <= n_(j,d+1)` the code of size `2^(n_(j,d))` has an error of at most `3/t`, with `G(t) >= n`. These intervals cover all `n >= 0`, since `n_(j,L_j) = n^(j+1)`, `n^(1) = 0` and `2^(-n^(j)) <= δ_j -> 0`. We may assume that `G` is nondecreasing. Put

    η(n)  =  3 / inf{ t >= 1 : G(t) >= n }.

This tends to 0, and it does not depend on `T` or `p`.

## 6. The isomorphism

The codes extend each other. So they define a map `π: X -> {0,1}^N = [0,1)`, which preserves the measure. Let `D` be the group of the dyadic rationals mod 1, acting on `[0,1)` by rotations. Up to a null set, `y - y'` is in `D` exactly if the digits of `y` and `y'` agree from some place on.

- *`π` is injective on a set of full measure.* By 3. and Borel and Cantelli `π(x)` determines the atom of `P_j` for all large `j`, so for all `j`.
- *`π(x)` and `π(Tx)` agree from some place on, for almost all `x`.* The defects tend to 0, and if `π_Q(x)` is in `Def` for one code, then all later digits of `x` and `Tx` agree.
- *If `π(x)` and `π(x')` agree from some place on, then `x` and `x'` are on the same orbit, for `x, x'` in an invariant set of full measure.* Let `Q^(j+1) = Q^(j) x F_j`. By 4. and Borel and Cantelli, for large `j` the coordinate `f` of `x` in `F_j` is not exceptional. For large `j` it is also the coordinate of `x'`, and all later digits agree. So the first digits of `x` and `x'` are in the same column of `Q^(j+1)`. So for some `k` the point `T^k x` has the same first digits as `x'`; its later digits are those of `x`, so those of `x'`. Hence `T^k x = x'`.

So `π` maps the orbit relation of `T` onto that of `D`, and gives an isomorphism `θ_0` of `M_T` onto `M = L^∞[0,1) x D` with `θ_0(A_T) = L^∞[0,1)`. Let `N_n` be generated by the functions that are constant on the dyadic intervals of length `2^(-n)` and by the rotation by `2^(-n)`. This is a `2^n x 2^n` matrix algebra, `N_n ⊂ N_(n+1)`, and the union is dense.

Let `n_(j,d) <= n <= n_(j,d+1)`, and take the code of size `2^(n_(j,d))`. On the fibre of `a` in `Def` `T` replaces the first digits `a` by `σ(a)` and keeps the others; so it is a rotation there by a multiple of `2^(-n_(j,d))`. So the part of `θ_0(u_T)` that belongs to `Def` is in `N_n`, and the rest has square norm equal to the defect. In the same way `θ_0(p)` differs from a diagonal projection in `N_n` only on a set of measure `e(j,d)`. This proves Theorem 1. ∎

## 7. Theorem 2

Let `S` be ergodic with discrete spectrum. By Halmos and von Neumann it is a rotation on a compact abelian group `K`, and the dual of `K` is the group `Δ` of the eigenvalues, a countable infinite subgroup of the circle. The characters in `A_S` generate `A_S`, and they multiply `u_S` by eigenvalues. So `M_S = L^∞[0,1) x Δ`, where `Δ` acts by rotations and `u_S` is the function `e^(2πix)`. By Dye there is an automorphism of the space `[0,1)` that maps the orbits of `D` to the orbits of `Δ`. It gives an isomorphism `Θ: M -> M_S` with `Θ(L^∞[0,1)) = L^∞[0,1)`; we fix one for each `S`. Let `θ = Θ θ_0`. Then `θ^(-1)(u_S)` is in `A_T`.

For `y` in `M_S` let `V_K(y)` be the sum of the square norms of its Fourier coefficients of index at least `K` in absolute value. The unit ball of `Θ(N_n)` is compact in 2-norm, and there `V_K` is continuous and decreases to 0. So by Dini's theorem `r_n(K) = sup{ V_K(y) : y in Θ(N_n), ||y|| <= 1 } -> 0` for `K -> ∞`. This depends only on `S` and `n`. By Theorem 1, with the elements of the unit ball of `N_n` found in Section 6,

    V_K(θ(u_T)), V_K(θ(p))  <=  2 η(n) + 2 r_n(K)      for all n and K.

So both are at most `r(K) = inf over n of 2 η(n) + 2 r_n(K)`, which tends to 0 and depends only on `S`. Choose `0 = K_0 < K_1 < ...` with `r(K_i) <= 2^(-i)` for `i >= 1`, and let `φ_S(t) = i` for `K_i <= t < K_(i+1)`. Then `Σ_k φ_S(|k|) ||a_k||_2^2 = Σ_(i >= 1) V_(K_i) <= 1` for `θ(u_T)` and for `θ(p)`. ∎
