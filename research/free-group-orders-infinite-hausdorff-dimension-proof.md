---
rg: 2
id: free-group-orders-infinite-hausdorff-dimension-proof
kind: route
title: "Toss coins for the signs of independent commutators and use the mass distribution principle; for BS(1,2) use Lebesgue measure on the line, for nilpotent groups count sign patterns"
target: free-group-orders-infinite-hausdorff-dimension
requires:
  - left-orderable-subexponential-growth-containing-q
---

## 0. Notation and two standard facts

`Γ` is a group with a finite symmetric system of generators, `B_n` the ball of radius `n` around `1`, and `LO(Γ)` the set of its left orders. A left order is given by its set `P` of positive elements: `P P ⊂ P`, and `Γ` is the disjoint union of `P`, `{1}`, `P^{-1}`. *The cylinder of level `n`* of a left order is the set of all left orders with the same positive elements in `B_n`. The distance of two different left orders is `2^{-n}`, `n` the largest number such that they have the same cylinder of level `n`. (One can also ask that the orders agree on all pairs in `B_n`. This means the same positive elements in `B_{2n}`, so it replaces the distance by its square root, up to a factor `2`, and does not change whether the dimension is zero, positive and finite, or infinite.)

*(0.1) Lower bound.* *Let `μ` be a Borel probability measure on a closed set `Z` of left orders, and let `s > 0`, `C > 0` be such that `μ(D) <= C 2^{-sn}` for all `n` and all cylinders `D` of level `n`. Then the Hausdorff dimension of `Z` is at least `s`.* This is the mass distribution principle: a set `U` with more than one point and diameter `2^{-n}` lies in a cylinder of level `n`, so `μ(U) <= C diam(U)^s`; points have measure `0`; so for each countable cover `1 <= Σ μ(U_i) <= C Σ diam(U_i)^s`.

*(0.2) Upper bound.* *Let `N_n` be the number of cylinders of level `n`. The Hausdorff dimension of `LO(Γ)` is at most `liminf (log_2 N_n)/n`.* The cylinders of level `n` are `N_n` sets of diameter at most `2^{-n}` that cover.

A consequence of (0.1): *if `μ(D) <= 2^{-N(n)}` for all cylinders `D` of level `n`, and `N(n)/n -> ∞`, then the dimension is infinite.*

*(0.3) Tossing coins.* *Let `K` be a normal subgroup of the left-orderable group `Γ` such that `Γ/K` is left-orderable, let `R` be a normal subgroup of `K` such that `K/R` is abelian and torsion-free, and let `E` be a subset of `K` whose elements have different and linearly independent images in `K/R`. If `|E ∩ B_n|/n -> ∞`, then `LO(Γ)` has infinite Hausdorff dimension.*

*The orders.* Choose a basis of the rational vector space `(K/R) ⊗ Q` which contains the images of the elements of `E`, and well-order it. Fix left orders on `Γ/K` and on `R` (a subgroup of `Γ`). Attach to each basis vector a sign: `+1` if it does not come from `E`, and an arbitrary sign `σ_e` if it comes from `e` in `E`. Call `g` in `Γ`, `g ≠ 1`, positive if

- `g` is not in `K` and its image in `Γ/K` is positive, or
- `g` is in `K`, not in `R`, and the first non-zero coefficient of the image of `g` in the basis has the attached sign, or
- `g` is in `R` and positive there.

This is a left order: of `g` and `g^{-1}` exactly one is positive. If `g, h` are positive and of the same kind, then `gh` is of this kind and positive. If they are of different kinds, then `gh` is of the kind that comes first in the list and has the same image there as that factor.

*The measure.* Choose the signs `σ_e` independently, each value with probability `1/2`. The sign of a given `g` depends on at most one `σ_e`, so the left order depends continuously on the signs, and we get a Borel probability measure `μ` on `LO(Γ)`. An element `e` of `E` is positive if and only if `σ_e = 1`. In a cylinder of level `n` the signs of all `e` in `E ∩ B_n` are fixed. So its measure is at most `2^{-N(n)}` with `N(n) = |E ∩ B_n|`, and the consequence of (0.1) applies.

## 1. Groups that map onto `F_2/F_2''`

Let `F = F_2` be free on `a, b`, `M = F/F''`, and let `π: Γ -> M` be onto, `Γ` finitely generated and left-orderable. Let `R` be the kernel of `π` and `K` the preimage of `M' = F'/F''`. So `R ⊂ K` are normal in `Γ` and `Γ/K = Z^2`.

*(1.1) The images of `e_{ij} = a^i b^j [a,b] b^{-j} a^{-i}`, `(i,j)` in `Z^2`, form a basis of the free abelian group `F'/F''`.* Here `[a,b] = a b a^{-1} b^{-1}`. The elements `a^i b^j` are a Schreier transversal for `F'`. So `F'` is free on the elements `c_{ij} = a^i b^j a b^{-j} a^{-i-1}`, `j ≠ 0`; put `c_{i0} = 1`. Then `e_{ij} = c_{ij} c_{i,j+1}^{-1}`. So in `F'/F''`, for each `i`, `e_{i0} = -c_{i1}`, `e_{i1} = c_{i1} - c_{i2}`, and so on, and `e_{i,-1} = c_{i,-1}`, `e_{i,-2} = c_{i,-2} - c_{i,-1}`, and so on. This is a change of basis.

Choose `a', b'` in `Γ` with `π(a') = a F''`, `π(b') = b F''`, and let `L` be the larger one of their lengths. Let `E` be the set of the elements `e'_{ij} = a'^i b'^j [a',b'] b'^{-j} a'^{-i}`. By (1.1) their images in `K/R = F'/F''` are linearly independent. The length of `e'_{ij}` is at most `L(2|i| + 2|j| + 4)`. Let `m = ⌊n/(2L)⌋ - 2`. If `m >= 0`, all `e'_{ij}` with `|i| + |j| <= m` lie in `B_n`, and there are `2m^2 + 2m + 1` of them. This number divided by `n` tends to infinity. By (0.3) the dimension is infinite. ∎

A group with a non-abelian free quotient maps onto `F_2`, hence onto `F_2/F_2''`: a non-abelian free group of finite rank maps onto `F_2`.

## 2. Bi-orders of free groups

Let `F = F_r` be free on `x_1, ..., x_r`, `r >= 2`. *The Magnus expansion* is the homomorphism from `F` to the units of the ring of formal power series with integer coefficients in the non-commuting variables `X_1, ..., X_r` with `x_i -> 1 + X_i`. It is injective (Magnus). Let `D_k` be the set of all `g` in `F` whose expansion is `1 +` terms of degree at least `k`, and for `g` in `D_k` let `g_k` be the homogeneous part of degree `k`. Then `D_k` is a normal subgroup; `g -> g_k` is a homomorphism from `D_k` to a free abelian group `A_k` of finite rank with the kernel `D_{k+1}`; `(h g h^{-1})_k = g_k` for all `h` in `F`; and the intersection of all `D_k` is `1`. For `u` in `D_k` and `v` in `D_l`

    [u, v] is in D_{k+l},   and   [u, v]_{k+l} = u_k v_l - v_l u_k,                             (2.1)

because `(1+α)(1+β)(1+α)^{-1}(1+β)^{-1} = 1 + (αβ - βα)(1+α)^{-1}(1+β)^{-1}`.

*(2.2) There are finite sets `S_0, S_1, ...` with: `S_m ⊂ D_{k(m)}` with `k(m) = 5·2^m`; the elements `g_{k(m)}`, `g` in `S_m`, are linearly independent; `S_m` has at least `2^{2^m}` elements; and there is a constant `L` such that all elements of `S_m` have length at most `4^m L`.*

For `S_0` take six commutators of weight 5 in `x_1, x_2` whose parts of degree 5 are linearly independent. They exist because the homogeneous part of degree 5 of the free Lie ring of rank 2 has rank `(2^5 - 2)/5 = 6` (Witt), this Lie ring lies in the ring of power series (Magnus, Witt), and its part of degree 5 is spanned by the brackets `[...[X_i, X_j], ...]` of length 5, which by (2.1) are the parts of degree 5 of the commutators of weight 5. Given `S_m`, number its elements and let `S_{m+1}` consist of all `[u, v]` with `u` before `v` in `S_m`. By (2.1) they are in `D_{2k(m)}`. If the elements `y_1, ..., y_d` of `A_k` are linearly independent, so are the products `y_i y_j` in `A_{2k}`, because the multiplication `A_k ⊗ A_k -> A_{2k}` of homogeneous polynomials in non-commuting variables is injective. So the elements `y_i y_j - y_j y_i`, `i < j`, are linearly independent. The length of `[u, v]` is at most `4 · 4^m L`. For the numbers `d_m = |S_m|` we have `d_0 = 6` and `d_{m+1} = d_m(d_m - 1)/2 >= d_m^2/3`, because `d_m >= 3`. So `d_m/3 >= (d_0/3)^{2^m} = 2^{2^m}`.

*The orders.* For each `k` choose a basis of the rational vector space `A_k ⊗ Q`, numbered in some way, which for `k = k(m)` contains the elements `g_k`, `g` in `S_m`. Attach to each basis vector a sign: `+1` for those which do not come from some `S_m`, and an arbitrary sign for the others. Call `g ≠ 1` positive if for the number `k` with `g` in `D_k` and not in `D_{k+1}` the first non-zero coefficient of `g_k` in the chosen basis has the attached sign. The product of two positive elements is positive, as in (0.3), and `h g h^{-1}` is positive if `g` is, because `(h g h^{-1})_k = g_k`. So this is a bi-order.

*The measure.* Choose the arbitrary signs independently with probability `1/2`. A cylinder of level `n >= L` has at most the measure `2^{-|S_m|}` for the largest `m` with `4^m L <= n`, because the signs of the elements of `S_m` are fixed. Since `4^{m+1} L > n`, we have `2^m > (1/2)(n/L)^{1/2}`, so `|S_m| >= 2^{(1/2)(n/L)^{1/2}}`, and this grows faster than every multiple of `n`. By (0.1), used for the closed set of bi-orders, its dimension is infinite. ∎

*Remark.* The exponent `|S_m|` grows even faster than every power of `n`. So the dimension of both spaces for `F_r` stays infinite if one replaces the distance `2^{-n}` by `2^{-n^k}`, for any `k`.

## 3. `BS(1,2)`

Let `Γ = <a, t | t a t^{-1} = a^2>`. This is the group of the maps `g(x) = 2^k x + b` of the real line with `k` in `Z` and `b` in `A = Z[1/2]`, where `a(x) = x + 1` and `t(x) = 2x`. We write `c` in `A` also for the map `x -> x + c`. Then `t^k c = (2^k c) t^k`. Write `>` for a left order.

*(3.1) All left orders.* Let `>` be a left order with `a > 1`. Then `c > 1` for all `c > 0` in `A`, because a power of `c` is a positive power of `a`. For `k` in `Z` the set of all `c` in `A` with `t^k > c` contains with `c` all smaller numbers. Let `s_k` in `[-∞, ∞]` be its supremum. So `s_0 = 0`. *Then there is an `x` in `[-∞, ∞]` with `s_k = (2^k - 1) x` for all `k ≠ 0`.*

If `c < s_l` and `d < s_k`, then `t^{k+l} = t^k t^l > t^k c = (2^k c) t^k > 2^k c + d`. So `s_{k+l} >= 2^k s_l + s_k` if `s_k, s_l > -∞`. In the same way `s_{k+l} <= 2^k s_l + s_k` if `s_k, s_l < ∞`. Put `x = s_1`.

- *`x` is finite.* By induction `s_k = (2^k - 1)x` for `k >= 1`. For `k >= 1`, `s_{-k} = ∞` would give `0 = s_0 >= 2^k s_{-k} + s_k = ∞`, and `s_{-k} = -∞` is impossible in the same way. So `0 = 2^k s_{-k} + s_k`, that is, `s_{-k} = (2^{-k} - 1)x`.
- *`x = ∞`.* By induction `s_k = ∞` for `k >= 1`. If `s_{-k} > -∞`, then `0 = s_0 >= 2^k s_{-k} + s_k = ∞`, a contradiction. So `s_{-k} = -∞`. The case `x = -∞` is the same.

Let `g = (b, k)`, that is, `g(y) = 2^k y + b`, with `k ≠ 0`. Then `g = b t^k`, so `g > 1` if and only if `t^k > -b`. So `g` is positive if `-b < s_k` and negative if `-b > s_k`. Let `y_g = -b/(2^k - 1)` be the fixed point of `g`. For `x ≠ y_g` the sign of `g` is known if we know which of the two numbers is larger. (It is the sign of `g(x) - x` if `x` is finite.) The elements `g` with `y_g = x` form together with `1` a cyclic group, because `k` determines `g`. The sign of a generator determines the signs of all.

*(3.2) The dimension is finite.* By (3.1) the positive elements in `B_n` are determined by: the sign of `a` (if `a < 1`, pass to the opposite order); the position of `x` with respect to the points `y_g`, `g` in `B_n`, `k ≠ 0`; and, if `x` is one of these points, one more sign. There are at most `2|B_n| + 3` positions, with `±∞`. So `N_n <= 4(2|B_n| + 3)`, and by (0.2) the dimension is at most `lim (log_2 |B_n|)/n`, which is finite. For the generators `a, t` it is at most `log_2 3`, because `|B_n| <= 2·3^n`.

*(3.3) The dimension is positive.* For `x` in `[0,1]` which is not a fixed point of an element `≠ 1` of `Γ`, let `>_x` be the left order in which `g` is positive if `g(x) > x`. Let `μ` be the image of the Lebesgue measure on `[0,1]` under `x -> >_x`. Let `k >= 0` and `0 <= p <= 2^k`. Write `p/2^k = Σ_{i=0}^k ε_i 2^{-i}` with `ε_i` in `{0,1}`. Then the map `y -> y + p/2^k` is

    a^{ε_0} t^{-1} a^{ε_1} t^{-1} ... t^{-1} a^{ε_k} t^k,

a word of length at most `3k + 1`. So the map `g_p(y) = 2y - p/2^k` is a word of length at most `3k + 2` in `a, t`. It has the fixed point `p/2^k`, and `g_p` is positive for `>_x` if and only if `x > p/2^k`. Let `L` be the larger one of the lengths of `a` and `t` in the given generators. If `n >= L(3k + 2)`, then in a cylinder of level `n` the signs of all `g_p` are fixed. So the set of the `x` with `>_x` in this cylinder lies in an interval of length `2^{-k}`, and the measure of the cylinder is at most `2^{-k}`. For `n >= 2L` take `k = ⌊(n/L - 2)/3⌋ >= n/(3L) - 5/3`. So the measure is at most `C 2^{-n/(3L)}` for all `n`, with a constant `C`. By (0.1) the dimension is at least `1/(3L)`. For the generators `a, t` this is `1/3`. ∎

## 4. Groups with a nilpotent subgroup of finite index

*(4.1) For each `h >= 0` there is a polynomial `p_h` with non-negative coefficients (so it is increasing) with: if `H` is a finitely generated left-orderable group which has a nilpotent subgroup of finite index and Hirsch length at most `h`, and if `S` is a finite subset of `H` with `m` elements, then the left orders of `H` give at most `p_h(m)` different sets of positive elements in `S`.*

Induction on `h`. For `h = 0` the group is finite and torsion-free, so trivial; `p_0 = 1`. Let `h >= 1`, `H ≠ 1`, and let a left order on `H` be given. `H` contains no free semigroup on two generators, so the order is Conradian. The convex subgroups of `H` form a chain, and `H` is finitely generated, so the union of all proper convex subgroups is not `H`: there is a largest proper convex subgroup. By Conrad's theorem it is the kernel of a homomorphism `τ: H -> R`, `τ ≠ 0`, such that each `g` with `τ(g) > 0` is positive. (Both facts are in the book of Deroin, Navas and Rivas, Chapter 3.) So the signs of the elements of `S` outside the kernel of `τ` are the signs of the numbers `τ(g)`.

`τ` is given by a linear map on the vector space `H^{ab} ⊗ R`, whose dimension is at most `h`. The linear maps on a space of dimension at most `h` give on `m` vectors at most `(h+1)(m+1)^h` different patterns of signs `+, 0, -`. (These are the faces of an arrangement of at most `m` hyperplanes in the dual space through `0`. A face of dimension `j` is an open cell in one of at most `(m+1)^{h-j}` subspaces of dimension `j`, and each of these is cut into at most `(m+1)^j` cells.)

The pattern determines `S_0 = {g in S : τ(g) = 0}`. Let `H_1` be the set of all `g` in `H` whose image in `H^{ab} ⊗ Q` lies in the span of the images of `S_0`. This subgroup is determined by the pattern, it contains `S_0`, and `τ = 0` on `H_1`. So `H/H_1` maps onto an infinite group and the Hirsch length of `H_1` is at most `h - 1`. `H_1` is finitely generated, because `H` has a nilpotent subgroup of finite index. The positive elements in `S_0` are given by a left order of `H_1`; there are at most `p_{h-1}(m)` possibilities. So `p_h(m) = (h+1)(m+1)^h p_{h-1}(m)` will do.

*(4.2)* `Γ` as in part 4 has polynomial growth. So by (4.1) with `S = B_n` the number `N_n` of cylinders of level `n` is at most a polynomial in `n`, and by (0.2) the dimension is zero. ∎

## 5. A group of subexponential growth with infinite dimension

We use the group `W` of `left-orderable-subexponential-growth-containing-q` and the notation of its proof, for a free abelian group `A` with the basis `a_1, a_2, ...`. So `W` is a finitely generated subgroup of `N^X ⋊ Γ`, where now `Γ` is Grigorchuk's torsion-free group; it is left-orderable and of subexponential growth.

For `p` in `X` and `j >= 1` let `ζ_{j,p}` be the function `X -> N` with the value `(0, a_j; 0)` at `p` and `1` elsewhere. By step 1 of that proof `ζ_{j,ρ} = [δ, g f g^{-1}]` for each `g` in `Γ` with `ρg = q_j`. The distance of `q_j` from `ρ` is at most `2^{j+1}/3`, so there is such a `g` of length at most `2^j`, and `ζ_{j,ρ}` has length at most `4·2^j + 4`. If `ph = ρ`, then `h ζ_{j,ρ} h^{-1} = ζ_{j,p}`. So `ζ_{j,p}` is in `W` and has length at most `4·2^j + 4 + 2d(p, ρ)`.

Let `K` be the subgroup generated by all `ζ_{j,p}`. It is the group of all functions with finite support and values in `Z_N = {(0, z; 0)}`. The elements `ζ_{j,p}` form a basis of this free abelian group. `Z_N` lies in the centre of `N`, and `Γ` permutes the `ζ_{j,p}` for each `j`. So `K` is normal in `N^X ⋊ Γ`.

*`W/K` is left-orderable.* It is a subgroup of the extension of `N^X/K` by `Γ`. The group `N^X/K` is an extension of `Z_N^X/K` by `(N/Z_N)^X`. The second group is abelian and torsion-free. So is the first: if a multiple of a function with values in the torsion-free group `Z_N` has finite support, the function has finite support. So all these groups are left-orderable.

Now use (0.3) for `W`, with this `K`, with `R = 1`, and with the set `E` of all `ζ_{j,p}`. If `n >= 64`, `2^j <= n/16` and `d(p, ρ) <= n/4`, then `ζ_{j,p}` has length at most `n/4 + 4 + n/2 <= n`. There are at least `log_2 n - 5` such `j >= 1`, and at least `n/4` such `p`, because `X` is a half-line that begins at `ρ`. So `|E ∩ B_n| >= (n/4)(log_2 n - 5)`, and `|E ∩ B_n|/n -> ∞`. ∎
