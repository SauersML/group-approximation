---
rg: 2
id: no-quantitative-ornstein-weiss-theorem-proof
kind: route
title: "One bad extension of the dyadic odometer, a lemma on the loss of integrability along a chain, and a lift of the group action to the extension"
target: no-quantitative-ornstein-weiss-theorem
requires: []
---

Notation as in the claim. `R` is the dyadic odometer, `B_G(r)` is the ball of radius `r` in `G`, and all generating sets are symmetric. The literature that is used is named where it is used; the list is at the end.

## 1. The transformation `T`

For `i >= 1` put `m_i = 2^i`, `σ_i = 2^(-i)`, `τ_i = 2^(-4i)` and `φ_i(t) = φ(t/i)`. We build `T` by cutting and stacking, without spacers. At stage `i` the space is divided into `m_i` towers, the *types* `1, ..., m_i`, all with the same height `H_i` and the same width. At stage 1 we have `H_1 = 1`. For the step from `i` to `j = i+1` we choose powers of two `r_1 < ... < r_(m_j)`, cut the old towers into columns of equal width, and stack them; the new tower of type `k` is

    ( 1^(r_k) 2^(r_k) ... m_i^(r_k) )^(N/r_k),        N = r_(m_j),        H_j = m_i N H_i,

where `l^r` means `r` columns of type `l` on top of each other. (The pattern is due to J. Feldman.) Each new tower contains `N` columns of each old type, so the widths fit.

A *block of level `i`* is an orbit piece that runs once through a tower of stage `i`. Let `ℓ_i(x)` be the type of the block of level `i` that contains `x`; each type has measure `1/m_i`. A block of level `j` and type `k` consists of *periods* of length `P_(j,k) = m_i r_k H_i`, and each period of `m_i` *runs* of length `r_k H_i`. On a run `ℓ_i` is constant, and in a period it takes each value equally often.

**The choice of the lengths.** Let `v_1 = 1`. At stage `j = i+1` put `u_(j,0) = v_i`, and choose for `k = 1, ..., m_j` one after the other

- **(a)** a number `D_(j,k-1) >= 1` with `u_(j,k-1) <= τ_j φ_j(D_(j,k-1))`, and then `r_k` with `u_(j,k-1) D_(j,k-1) <= τ_j r_k H_i`;
- **(b)** if `k < m_j`, a power of two `u_(j,k) > u_(j,k-1)` with `P_(j,k) <= τ_j φ_j(√u_(j,k))` and `P_(j,k) <= τ_j √u_(j,k)`.

Put `v_j = u_(j, m_j - 1)`. This is possible since `φ_j` is unbounded. The choices depend on `φ` only.

**`T` is an extension of `R`.** The position of `x` in its block of level `i`, modulo `H_i`, grows by 1 under `T`, and the position in the block of level `i+1` is congruent to it modulo `H_i`. As the `H_i` are powers of two that tend to infinity, the positions define a factor map from `T` to `R`.

**`T` is ergodic.** Let `L` be a level of a tower of stage `i` and `j > i`. All blocks of level `j` contain the same number of points of `L`, so the mean of `1_L` over each of them is `μ(L)`. An invariant set `E` is a union of blocks of level `j`, and `T` preserves `μ`. So `μ(E ∩ L) = μ(E) μ(L)`. The levels `L` generate, hence `μ(E) = μ(E)^2`.

**`T` has entropy 0.** An orbit piece of length `H_j` meets at most two blocks of level `j`. So for `i <= j` it has at most `H_j m_j^2` names with respect to the levels of stage `i`, and `log(H_j m_j^2)/H_j -> 0`.

## 2. Proof of Theorem B

Suppose that `T` and `R` are `φ`-integrably orbit equivalent. Then we may assume that both act on `(X, μ)` with the same orbits, `T x = R^(α(x)) x` and `R x = T^(β(x)) x`, and that `∫ φ(|α|/C) dμ + ∫ φ(|β|/C) dμ <= A < ∞`. (This copy of `R` has nothing to do with the factor map above.) For `j >= C` we have `φ_j(s) <= φ(s/C)`, so

**(1)**  `μ(|α| > s) <= A/φ_j(s)`  and  `μ(|β| > s) <= A/φ_j(s)`  if `φ_j(s) > 0`.

**Tiles.** Let `u` be a power of two. The orbits of `R` are divided into *tiles* of size `u`, the sets `{R^p y : 0 <= p < u}` with `y ≡ 0` modulo `u`; we call `p` the *position* of `R^p y`. A tile is a disjoint union of tiles of any smaller size. The positions in tiles of all sizes generate the measurable sets.

**Bad points.** Let `j >= max(C, 2)` and `i = j-1`. Let `N_j` be the set of all `x` for which one of the following holds:

- **(i)** `|β(R^q x)| > D_(j,k)` for some `|q| <= u_(j,k)` and some `0 <= k < m_j`;
- **(ii)** `ℓ_j(x) > k` and `T^a x` is not in the run of `x`, for some `|a| <= u_(j,k) D_(j,k)` and some `0 <= k < m_j`;
- **(iii)** `|α(T^a x)| > √u_(j,k)` for some `|a| <= P_(j,k)` and some `1 <= k < m_j`.

By (1), (a) and (b), the sets in (i) and (iii) have measure at most `3A τ_j` for each `k`. In (ii) the run of `x` has length at least `u_(j,k) D_(j,k)/τ_j` by (a), since `ℓ_j(x) > k`, so the measure is at most `2τ_j`. Hence `μ(N_j) <= m_j (6A+2) τ_j`.

A tile whose size is one of `u_(j,0), ..., u_(j, m_j - 1)` is *`j`-bad* if more than the fraction `σ_j/4` of its points lies in `N_j`. Let `Z_j` be the union of all `j`-bad tiles. Tiles of one size are disjoint, so

**(2)**  `μ(Z_j) <= m_j · (4/σ_j) · μ(N_j) <= (24A + 8) 2^(-j)`.

**Lemma 1.** *Let `Q` be a tile of size `u_(j,k)`, `0 <= k < m_j`, that is not `j`-bad.*

1. *If `ℓ_j > k` on `Q`, then `ℓ_i` is constant on `Q`. For `k = 0` this is always so.*
2. *If `k >= 1` and `ℓ_j = k` on `Q`, then `ℓ_i` takes each value on at most the fraction `1/m_i + σ_j` of `Q`.*

*Proof.* (1) Take `x` in `Q` outside `N_j`. By (i) every point of `Q` is `T^a x` with `|a| <= u_(j,k) D_(j,k)`. By (ii) it is in the run of `x`.

(2) Put `u = u_(j,k)`, `P = P_(j,k)`. Let `x` be a point of `Q` outside `N_j` whose position has distance at least `τ_j u` from both ends of `Q`. The period of `x` consists of points `T^a x` with `|a| < P`, and by (iii) and (b) `T^a x = R^b x` with `|b| <= P √u <= τ_j u`. So the period of `x` lies in `Q`. All `x` in `Q` are of this kind, except for at most the fraction `σ_j/4 + 4τ_j`, since `τ_j u >= 1`. In a period `ℓ_i` takes each value on the fraction `1/m_i`. So the fraction in question is at most `1/m_i + σ_j/4 + 4τ_j <= 1/m_i + σ_j`. ∎

**Tiles in different types look different.** Let `i_0 >= max(C, 4)`, to be chosen below. Give `x` the colour `ℓ_(i_0)(x)`. For two tiles `V, V'` of the same size let `d(V, V')` be the fraction of the positions at which their colours differ, and let `f_j(V) = |V ∩ Z_j|/|V|`. In this paragraph a *tile of level `i`* is a tile of size `v_i` for `i > i_0`, and a single point for `i = i_0`.

**Lemma 2.** *Let `i >= i_0`, and let `V, V'` be tiles of level `i` on which `ℓ_i` is constant, with two different values. Then*

    d(V, V')  >=  1 - Σ_(i_0 <= s < i) 2^(1-s) - Σ_(i_0 < j <= i) ( f_j(V) + f_j(V') ).

*Proof.* For `i = i_0` we have `d(V, V') = 1`. Let the claim hold for `i`, and let `j = i+1`. Let `V, V'` be tiles of size `v_j` with `ℓ_j = k` on `V` and `ℓ_j = k'` on `V'`, where `k < k'`. Then `1 <= k < m_j`. Cut `V` into tiles `Q_a` of size `u_(j,k)`, and these into tiles `q_(a,b)` of level `i`. Cut `V'` at the same positions into `Q'_a` and `q'_(a,b)`. Then `d(V, V')` is the mean of all `d(q_(a,b), q'_(a,b))`.

Every tile of level `i` is contained in `Z_j` or disjoint from it. Call `(a,b)` *good* if `q_(a,b)` and `q'_(a,b)` are disjoint from `Z_j`; the fraction of the others is at most `f_j(V) + f_j(V')`. If `(a,b)` is good, then `Q_a` and `Q'_a` are not `j`-bad, and by Lemma 1

- `ℓ_i` has one value `l'` on `Q'_a`, since `ℓ_j = k' > k` there;
- at most the fraction `1/m_i + σ_j` of `Q_a` has `ℓ_i = l'`;
- `ℓ_i` is constant on `q_(a,b)` (part 1 with `k = 0` for `i > i_0`; clear for `i = i_0`).

So at most the fraction `1/m_i + σ_j <= 2^(1-i)` of all pairs is good and has the same value on `q_(a,b)` and `q'_(a,b)`. For the other good pairs use the claim for `i`; for the remaining pairs use `d >= 0`. As the mean of `f_s(q_(a,b))` over all pairs is `f_s(V)`, taking the mean gives the claim for `j`. ∎

**The contradiction.** By (2) we can choose `i_0` such that `Σ_(j > i_0) μ(Z_j) <= 1/16`; the first sum in Lemma 2 is at most `1/4`. Let `i > i_0`, and let `V, V'` be independent random tiles of size `v_i`, each distributed like the tile of a random point. With probability at least `15/16`, `V` is not contained in `Z_(i+1)`, and then `ℓ_i` is constant on `V`, by Lemma 1, part 1, with `k = 0`. The probability that `ℓ_i` is constant on both with the same value is at most `1/m_i <= 1/32`. The mean of `f_j(V)` is `μ(Z_j)`. So by Lemma 2 the mean of `d(V, V')` is at least

    (3/4) (1 - 2/16 - 1/32) - 2/16  >  1/4        for all i > i_0.

On the other hand there are finitely many colours, and the positions in tiles generate. So for large `u` the colour of `x` is a function of the position of `x` in its tile of size `u`, except on a set of measure less than `1/8`, and then the mean of `d(V, V')` for tiles of size `u` is less than `1/4`. Since `v_i -> ∞`, this is a contradiction. ∎

## 3. Two lemmas

**Lemma 3 (loss).** *Let `Δ` be a group, and let `φ, ψ` be nondecreasing and unbounded. There is a nondecreasing unbounded `ω`, which depends only on `φ`, `ψ` and `Δ`, such that for all free ergodic actions `T, S, R` of groups `Γ, Δ, Λ`: if `T` and `S` are `φ`-integrably orbit equivalent, and `S` and `R` are `ψ`-integrably orbit equivalent, then `T` and `R` are `ω`-integrably orbit equivalent.*

*Proof.* Choose integers `a_1 < a_2 < ...` with `φ(√a_n) >= 4^n` and then `b_1 < b_2 < ...` with `b_n >= a_n` and `ψ(√b_n) >= 4^n |B_Δ(a_n)|`. Let `ω(t)` be the number of `n` with `a_n b_n <= t`. We may assume that all actions are on one space, with `T_g x = S_(α(g,x)) x` and `S_h x = R_(γ(h,x)) x`, one constant `C` for both pairs, and a bound `A` for the sum of all the integrals. The cocycle from `T` to `R` is `κ(g,x) = γ(α(g,x), x)`. Let `g` be a generator. If `|α(g,x)| <= a_n`, and `|γ(h, S_(h') x)| <= b_n` for all generators `h` of `Δ` and all `h'` in `B_Δ(a_n)`, then `|κ(g,x)| <= a_n b_n` by the cocycle identity. If `a_n >= C^2`, then `a_n/C >= √a_n` and `b_n/C >= √b_n`, so

    μ( |κ(g, ·)| > a_n b_n )  <=  A/φ(√a_n) + |B_Δ(a_n)| A/ψ(√b_n)  <=  2A · 4^(-n).

The sum over `n` is finite. So `∫ ω(|κ(g,x)|/2) dμ < ∞`. For the cocycle from `R` to `T` exchange `φ` and `ψ`, and take the smaller one of the two functions. ∎

**Lemma 4 (lifting).** *Let `σ` be a free ergodic action of `G` with the same orbits as `R`, so `σ_g x = R^(c(g,x)) x`, and let `π` be a factor map from an ergodic `T` to `R`. Then `σ^T_g y = T^(c(g, πy)) y` is a free ergodic action of `G` with the same orbits as `T`, and its two cocycles with `T` have the same distributions as those of `σ` with `R`. If `G` is amenable and `T` and `σ` have entropy 0, so has `σ^T`.*

*Proof.* By the cocycle identity of `c` this is an action, and `π` is a factor map from `σ^T` to `σ`. So it is free. It preserves the measure, since each `σ^T_g` is piecewise a power of `T`. For `y` let `g` be the element with `σ_g(πy) = R(πy)`. As `R` is free, `c(g, πy) = 1` and `σ^T_g y = T y`. So the orbits are those of `T`, and `σ^T` is ergodic. Both cocycles are functions of `πy`.

For the entropy let `𝒜` be the σ-algebra of the factor. The cocycle `c(g, πy)` is `𝒜`-measurable, so by Rudolph and Weiss, Theorem 2.6, the conditional entropy `h(·, P | 𝒜)` of every finite partition `P` is the same for `T` and `σ^T`. For `T` it is 0. So for every `ε > 0` there is an `𝒜`-measurable finite partition `Q` with `h(σ^T, P) <= h(σ^T, P ∨ Q) <= h(σ^T, Q) + ε` (their Definition 2.4), and `h(σ^T, Q) = 0`, since `σ` has entropy 0. ∎

## 4. Proof of Theorem A

Replacing `φ(t)` by `inf_(s >= t) φ(s)` we may assume that `φ` is nondecreasing and unbounded. The group `G` has a free action by homeomorphisms of a compact space with topological entropy 0 (Downarowicz, Huczek and Zhang, Theorem 6.1). It has an ergodic invariant measure, since `G` is amenable; this measure has no atoms, since `G` is infinite and acts freely, and its entropy is 0 by the variational principle. So `G` has a free ergodic action of entropy 0. By Ornstein and Weiss and by Connes, Feldman and Weiss it has the orbits of a single transformation, which is ergodic, and by Dye this is orbit equivalent to `R`. So there is such an action `σ` on the space of `R` with the orbits of `R`. Fix it. There is an unbounded nondecreasing `ψ` for which `σ` and `R` are `ψ`-integrably orbit equivalent, since only finitely many measurable functions with finite values have to be integrated.

Suppose that all free ergodic actions of `G` with entropy 0 are `φ`-integrably orbit equivalent to `S`. Let `T` be any ergodic extension of `R` with entropy 0, and `σ^T` the action of Lemma 4. Then

    T  ~  σ^T   (ψ),        σ^T  ~  S   (φ),        S  ~  σ   (φ),        σ  ~  R   (ψ),

where `ψ` is the same for all `T`. Apply Lemma 3 three times; the groups in the middle are `G`, `Λ` and `G`. There is one unbounded nondecreasing `ω`, which depends only on `φ`, `ψ`, `G` and `Λ`, such that every such `T` is `ω`-integrably orbit equivalent to `R`. This contradicts Theorem B. ∎

**Which cocycles are used.** The proof of Theorem B uses both, `β` in (i) and `α` in (iii).

## Literature used

- H. A. Dye, *On groups of measure preserving transformations. I*, Amer. J. Math. 81 (1959), 119-159.
- D. S. Ornstein, B. Weiss, *Ergodic theory of amenable group actions. I. The Rohlin lemma*, Bull. Amer. Math. Soc. (N.S.) 2 (1980), 161-164.
- A. Connes, J. Feldman, B. Weiss, *An amenable equivalence relation is generated by a single transformation*, Ergodic Theory Dynam. Systems 1 (1981), 431-450.
- D. J. Rudolph, B. Weiss, *Entropy and mixing for amenable group actions*, Ann. of Math. 151 (2000), 1119-1150, [arXiv:math/0005304](https://arxiv.org/abs/math/0005304).
- T. Downarowicz, D. Huczek, G. Zhang, *Tilings of amenable groups*, J. reine angew. Math. 747 (2019), 277-298, [arXiv:1502.02413](https://arxiv.org/abs/1502.02413).
- J. Feldman, *New K-automorphisms and a problem of Kakutani*, Israel J. Math. 24 (1976), 16-38, for the pattern of the blocks (known to us through C. Correia, [arXiv:2504.02021](https://arxiv.org/abs/2504.02021)).
