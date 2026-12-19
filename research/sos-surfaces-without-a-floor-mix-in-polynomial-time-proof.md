---
rg: 2
id: sos-surfaces-without-a-floor-mix-in-polynomial-time-proof
kind: route
title: "Lower the boundary by one level, one site at a time: every stage is a warm start, and the only long object is a diagonal step, a random word in two letters with rare defects"
target: sos-surfaces-without-a-floor-mix-in-polynomial-time
requires: []
---

`c` is an absolute constant that may change from line to line. `ε` stands for numbers that depend on `β` only and tend to 0 as `β -> ∞`; they may change too. `β` is larger than an absolute constant and `L` is larger than a constant that depends on `β`. `Osc(f) = max f - min f`.

Weak Poincaré inequalities with warm starts, and the idea of passing through a chain of equilibria that are warm starts for each other, are used in this way by Ganguly and Gheissari (https://arxiv.org/abs/2611.31180) for the Ising model in the plane, where the domain grows site by site. Here the boundary height sinks site by site. Sweeping the square in diagonal strips from a corner, and the fact that in equilibrium the one open contour stays near the diagonal, are already in Caputo, Lubetzky, Martinelli, Sly and Toninelli, https://arxiv.org/abs/1205.6884, Section 8. There strips of width `L^(1/2+ε)` relax one after the other, which gives `exp(L^(1/2+o(1)))`. Here the boundary sinks one site at a time, and the open line itself is shown to relax in polynomial time. The expansion for the law of an open contour is in their Appendix A.3 as well.

## 0. Setting

`Λ = {1..L}^2`. For a boundary function `ξ` on the neighbours of `Λ` and an interval `J` of integers, `π^(ξ,J)` is the probability on `J^Λ` proportional to `exp(-β H)`, `H(η) = Σ |η_x - η_y|` over the edges of `Z^2` that meet `Λ`, with `η = ξ` outside. Each site is resampled from its conditional law at rate 1. The Dirichlet form is `E(f) = Σ_v π(Var_v f)`. A measure satisfies `WPI(α,δ)` if `Var(f) ≤ α E(f) + δ Osc(f)^2` for all `f`.

**Lemma 1.** If `WPI(α,δ)` holds for `π` and `ν ≤ Bπ`, then `||νP_t - π||_TV ≤ B(e^(-t/α) + δ^(1/2))`.

*Proof.* Let `f = dν/dπ` and `V(t) = Var(P_t f)`. Then `V' = -2E(P_t f) ≤ -(2/α)(V - δB^2)`, since `Osc(P_t f) ≤ B`. So `V(t) ≤ B^2(e^(-2t/α) + δ)`, and the distance is at most `V(t)^(1/2)/2`. QED

**Lemma 2 (cutting).** Let `P` be a probability and `R(x,dx')` a kernel. Suppose `Var(g) ≤ K E∫R(x,dx')(g(x)-g(x'))^2 + δ Osc(g)^2` for all `g`. Then for every set `G`

`Var(g) ≤ 2K E∫R(x,dx') 1{x,x' in G}(g(x)-g(x'))^2 + (2δ + 2Km + 2P(G^c)) Osc(g)^2`,

where `m = E∫R(x,dx') 1{exactly one of x, x' is in G}` is the mass that crosses. If `R` has total mass at most `r` and the image of `P(dx)R(x,dx')` in `x'` is at most `bP`, then `m ≤ (r+b)P(G^c)`.

*Proof.* Replace `g` outside `G` by one of its values, apply the inequality to the new function, and use `Var(g) ≤ 2Var(ĝ) + 2E(g-ĝ)^2`. QED

## 1. The theorem follows from one inequality

Number the `4L` neighbours of `Λ` as `b_1, b_2, ...`: first, alternately, the top side from right to left and the right side from top to bottom; then, alternately, the left side from top to bottom and the bottom side from right to left. Let `ξ_(h,i)` be `h-1` on `b_1..b_i` and `h` on the others.

**Proposition 3.** Let `J = [a,b]` with `h-1-a ≥ log L`, `b-h ≥ log L` and `|J| ≤ 5L`. Then `π^(ξ_(h,i),J)` satisfies `WPI(L^(cβ), L^(-30))`, for all `i` in `{0..4L}`.

*Proof of the theorem.* Let `log L ≤ n ≤ L`, `m = ceil(log L)`, `J = [-n, n+2m]`. Let `X` be the dynamics on `[-n,n]^Λ` with boundary height 0 and `X_0 = n` everywhere. Let `Y` be the dynamics on `J^Λ` whose boundary height runs through `ξ_(h,0), ..., ξ_(h,4L)` for `h = n+m, n+m-1, ..., 1`, each for a time `t_0 = L^(cβ) · 40 log L`, and `Y_0 ~ π^(n+m,J)`. By (4) below, `Y_0 ≥ n` everywhere except with probability `L^(-30)`. The boundary heights of `Y` are at least 0 and its interval reaches higher, so in the monotone coupling `Y_0 ≥ X_0` implies `Y_t ≥ X_t`.

Two consecutive boundary functions differ by 1 at one site, which has one neighbour in `Λ`. So the weights change by a factor in `[e^(-β), e^β]` and the density of one equilibrium with respect to the next is at most `e^(2β)`. By Lemma 1 and Proposition 3, each stage adds at most `L^(-14)` to the distance between the law of `Y` and the present equilibrium. There are at most `10L^2` stages. At the end the law of `Y` is within `L^(-11)` of `π^(0,J)`, and this is within `L^(-30)` of `π^(0,[-n,n])`, by (4). The latter is symmetric, so `E X_t(v) ≤ E Y_t(v) + L^(-29) ≤ L^(-9)`. By symmetry the dynamics `X'` from the lowest start has `E X'_t(v) ≥ -L^(-9)`. In the monotone coupling every other start lies between, and `P(X_t ≠ X'_t) ≤ Σ_v E(X_t(v) - X'_t(v)) ≤ 2L^(-7)`. So `t_mix ≤ 10L^2 t_0`. QED

It remains to prove Proposition 3. We may take `h = 1`. By the symmetry `η -> 1-η` together with a rotation by 180 degrees we may take `i ≤ 2L`.

## 2. Contours

Dual vertices are the points of `(Z+1/2)^2`. For each `j` the dual edges between `{η ≥ j}` and `{η < j}` form curves; where four of them meet, the curves are separated by cutting off the south-west and the north-east corner. For `0 < i ≤ 2L` there is exactly one open curve, at `j = 1`: the *step* `S`. It leads from a point `p` on the top line of the square to a point `q` on the right line. If the first `k` sites of the top side and the first `k'` of the right side have height 0, then `|k-k'| ≤ 1`, `p = (L+1/2-k, L+1/2)` and `q = (L+1/2, L+1/2-k')`. All other curves are loops. A *contour* is a pair `C = (γ,m)`, where `γ` is a loop and `|m| ≥ 1` the number of levels at which it occurs, with `m > 0` if the inside is higher. Put `||C|| = |m||γ|` and `w(C) = e^(-β||C||)`. Let `Φ` be the set of contours and `Q_S` the part of `Λ` below `S`. 

For a curve `C` let `H(C)` be its higher side. (For the step, close `S` outside the square by a path up from `p`, round the left and the bottom side, and into `q` from the right. Then it is a loop in a larger box.) Two curves with different loops are *compatible* if

* (i) one of `H(C)`, `H(C')` contains the other, or
* (ii) `H(C)` and `H(C')` are disjoint, and at each common vertex one curve cuts off the south-west corner and the other the north-east corner, or
* (iii) the complements of `H(C)` and `H(C')` are as in (ii).

Two contours with the same loop are never compatible. Two facts:

1. `η = 1_(Q_S) + Σ_(C in Φ) m_C 1_(int γ_C)` and `H(η) = |S| + Σ ||C||`.
2. The pairs `(S,Φ)` that occur are exactly those in which any two of the curves are compatible.

*Proof of 2.* With the corners cut off, nested level sets stay nested, so the level lines of a surface do not cross. Hence the higher sides of two of them are nested, or disjoint, or have disjoint complements. In the last two cases they share no edge, because at a common edge both would have the same higher side. So they meet only at vertices, and there the corner rule leaves only the pair of corners in (ii). Conversely, let a pairwise compatible family be given. Curves through a common edge are in case (i), since (ii) and (iii) exclude a common edge. So they are totally ordered by `H`, with the same order at both ends of the edge. At a vertex the arcs of the family are pairwise nested, or a pair of opposite corners as in (ii), or the complements of such a pair, and one checks that they are the level arcs of their local sum. The level line at level `j` therefore follows the curve of the same rank from edge to edge, and the level lines of the sum are the given curves. QED

For closed loops this is in print: H. Lacoin, https://arxiv.org/abs/1703.06162, Lemma 4.1, and https://arxiv.org/abs/1712.03736, Lemma 3.1, with the mirror image of the corner rule used here.

*Compatibility is local.* Consider the maximal common paths of two curves; such a path may be a single vertex. The curves are incompatible exactly if, along one of these paths and at the arcs that enter and leave it, the higher sides are neither nested nor a pair of corners as in (ii) or (iii). (It is not enough to look at single edges and vertices: two curves can cross along a common path.) So incompatible curves have a common vertex, and the relation also makes sense between a contour and an open curve whose higher side lies to its right.

So with heights in all of `Z`, the law `π` has `π(S,Φ)` proportional to `e^(-β|S|) Π w(C)`, and given `S` the contours form a gas with a hard core. There are at most `3^l` curves of length `l` from a given vertex, so for large `β`

(3) `Σ_(C' incompatible with C) w(C')||C'|| ≤ ||C||/2`.

Let `N_v = Σ |m_C|` over the contours around `v`. In a gas with a hard core, `P(C_1..C_r in Φ) ≤ Π w(C_i)`. Hence

(4) `P(some ||C|| > log L) ≤ L^(c-β)` and `P(some N_v ≥ s) ≤ 2L^2 e^(-3βs)`,

the second by summing `Π w(C)e^(3β|m_C|)` over the sets of contours around `v` and `||C|| ≥ 4|m_C|`. The same holds for each given `S`. Removing a set of contours from the list of the permitted ones divides the partition function by at most `Π(1+w(C))` over this set.

**The interval `J`.** Let `E*(f)` be the sum of `π(η)(f(η) - f(η'))^2` over all pairs such that `η` and `η'` differ by 1 at one site and have all heights in `[-log L, 1+log L]`. We shall prove for heights in `Z`

(5) `Var(f) ≤ L^(cβ) E*(f) + L^(-31) Osc(f)^2`.

This gives Proposition 3. Indeed `[-log L, 1+log L]` lies in `J`, and `π^(ξ,J)` is `π` conditioned on `J^Λ`, an event of probability at least 1/2 by (4). For `f` on `J^Λ` let `f̂ = f` there and constant outside. Then `Var(f) ≤ 2Var_π(f̂)`, and all pairs in `E*(f̂)` lie in `J^Λ`. In such a pair the conditional probability of the new height, given the neighbours, is at least `L^(-9β)/|J|`. So `E*(f̂) ≤ L^(cβ) E(f)`.

## 3. The contours relax for a given step

**Lemma 4.** `E Var(f | S) ≤ L^(cβ) E*(f) + L^(-β/3) Osc(f)^2`.

*Proof.* Fix `S`. Let each contour of `Φ` vanish at rate 1, and let each compatible contour `C` appear at rate `w(C)`. This is reversible. Measure the distance of two families by the sum of `||C||` over their difference. If the families are `Φ` and `Φ + C`, the distance `||C||` disappears at rate 1, and by (3) new differences come at rate at most `||C||/2`. So the expected distance decreases at rate at least 1/2, and the spectral gap is at least 1/2. (The state space is infinite. Functions of finite support are bounded and Lipschitz, and the distance has a second moment; so the contraction gives the decay of their variance, and they are dense in `L^2`. The same remark applies in section 5. This is Proposition 29 of Y. Ollivier, https://arxiv.org/abs/math/0701886 (version 4), for the process at a fixed time.) Hence

`Var(f|S) ≤ 2 E[ Σ_(C in Φ) (f(Φ) - f(Φ - C))^2 | S ]`.

Apply Lemma 2 with `G = {||C|| ≤ log L for all C, N_v ≤ (log L)/2 for all v}`. The mass that crosses between `G` and `G^c` is at most `E[|Φ| 1_(G^c)] ≤ L^(-β/3)/10`. Inside `G`, remove `C = (γ,m)` by `|m|` sweeps, each changing the heights in `int γ` by 1, one site after the other in lexicographic order. At each moment the energy is at most `H(η) + 2||C||`, because the boundary of the part already changed consists of a part of `γ` and of a cut of at most `|γ|` edges. So each surface `ζ` on the way has `π(η) ≤ L^(2β) π(ζ)`. There are at most `(log L)^2` changes, and `ζ`, the changed site, `C` and the number of the sweep determine `η`; for a given site there are at most `L^c` such `C`. The Cauchy-Schwarz inequality gives the claim. (On the way `S` may change; this does no harm, as we sum over `S`.) QED

If there is no step (`i = 0`), (5) is proved. From now on `0 < i ≤ 2L` and `g(S) = E[f|S]`. We need `Var(g)`.

## 4. The step as a word

For a dual vertex `z = (x,y)` put `t(z) = x-y` and `s(z) = x+y`. The step `+` to the right changes `(t,s)` by `(1,1)`, the step `-` downwards by `(1,-1)`. From `p` to `q`, `t` grows by `T = k+k'` and `s` by `Y = k-k'`, `|Y| ≤ 1`.

**Weights.** Whether a curve is compatible with `S` is decided with `S` continued by one edge upwards from `p` and one edge to the right from `q`. By (3) and its versions with exponential weights the cluster expansion converges: the partition function of the contours compatible with `S`, divided by the one without `S`, is `exp(-Σ φ(D))` over the clusters `D` in `Λ` incompatible with `S`, where `Σ_(D through z) |φ(D)|e^((β-c)||D||) ≤ 1` for each vertex `z`. So `π(S)` is proportional to `u(S)ρ(S)`, where

`u(S) = exp(-β|S| - Σ φ(D))` over all clusters of the plane incompatible with `S`, for all *admissible* curves from `p` to `q` in the plane: paths of dual edges that use no edge twice and that, at a vertex visited twice, cut off the south-west and the north-east corner. Their higher side lies to the right,

`ρ(S) = 1{S in the closed square} exp(Σ φ(D))` over the incompatible clusters not inside `Λ`.

If `d(z)` is the distance from `z` to the complement of `Λ`, then

(6) `|log ρ(S)| ≤ ε Σ_(z in S) e^(-2d(z))` for `S` in the square, and `ρ(S) = 0` otherwise.

**Positive weights.** Let `n_D(S)` be the number of visits of `S` to vertices of `D`. Then `Σ_D |φ(D)|n_D(S) = κ(|S|+1)` with a constant `κ ≤ ε`. With `β' = β+κ` and `1 + q(D;S) = exp(|φ(D)|n_D(S) - φ(D)1{D incompatible with S})` we have `q ≥ 0` and

`u(S) = e^(-κ) e^(-β'|S|) Π_D (1 + q(D;S)) = e^(-κ) Σ_𝒟 e^(-β'|S|) Π_(D in 𝒟) q(D;S)`.

So `u` is the marginal of a positive weight on *decorated* curves `x = (S,𝒟)`. A time `j` is a *renewal* of `x` if `S` visits `{t = j}` exactly once and no `D` in `𝒟` meets `{t = j}` or has vertices on both sides. At the renewals `x` falls into *letters*, and the weight is the product of the weights of the letters. A letter of duration 1 is one step `+` or `-` without decoration, with weight `e^(-β')`. The other letters are called *defects*. A defect `a` has a duration `t_a ≥ 2`, a displacement `s_a`, and a size `|a|`, the number of its edges plus the sizes of its clusters. If `S` makes `b` backward steps in `a`, there are `t_a + 2b` edges. Each time strictly inside is visited twice or met by a cluster, so `t_a - 1 ≤ 2b + e`, where `e` is the total size of the clusters. There are at most `3^(t_a+2b)` curves, and the clusters of total size `e` contribute at most `e^(c(t_a+2b+1) - (β-c)e)`. Hence

`Σ_a weight(a) e^(β't_a) e^(β|a|/6) ≤ Σ_(j ≥ 1) (j+1)e^(-(β/2-c)j) ≤ e^(-β/3)`.

Multiply the weight of each letter by `e^(λ·duration)` with `λ` such that the sum over all letters is 1. This changes nothing for given end points. The letters now have probabilities `p_+ = p_- = p = 1/2 - ε` and `p_a`, with

(7) `Σ_a p_a e^(β|a|/7) ≤ ε`.

By a reflection and `η -> 1-η` the mean of `s_a` is 0. The same bounds hold for the pieces before the first and after the last renewal.

For independent letters, the probability that some partial sum equals `(T',Y')` is at least `c(T')^(-1/2)` when `T'+Y'` is even and `|Y'| ≤ 1`. *Proof.* The time `T'` is missed with probability at most `Σ_(m ≥ 1) P(t_x > m) = Σ_a p_a(t_a-1) ≤ ε`. At most `T'` letters begin before `T'`. So the defects among them have a total duration with mean at most `εT'`, and a total displacement with mean 0 and second moment at most `εT'`, by Wald's identities. Hence with probability at least 1/2 the time `T'` is hit, the defects before it last at most `T'/4` together, and they displace by at most `(T')^(1/2)`. Given the places and kinds of the defects, the other letters are `n ≥ 3T'/4` fair signs. They have to add up to a number of absolute value at most `(T')^(1/2)+1`, and it has the parity of `n`, because `t_a+s_a` is even for every defect (`t+s = 2x`). By Stirling's formula this has probability at least `c(T')^(-1/2)`. For small `T'` take the words without defects. QED So conditioning on the end point costs at most a factor `L`, for `L` large.

**Constants.** `ℓ = log L`, `ℓ_1 = C_1 log L`, with absolute constants `1 << C_1 << C_3`, chosen in this order; after them `β_0`. Lemma 5 has a further parameter `A`; we shall take `A = C_1`.

**Short steps.** Let `T ≤ C_3 log L`. By (6) and `|φ|`-bounds, `π(S)` has weight between `e^(-(β±ε)|S|)`, so `P(|S| > 4C_3 log L) ≤ L^(-β)`. Then

(8) `Var(g) ≤ K E∫R(S,dS')(g(S)-g(S'))^2 + L^(-40) Osc(g)^2`

holds with `K = 1`, `R(S,dS') = π(dS')` on the curves with at most `4C_3 log L` edges. For long steps we shall prove (8) with `K = L^c` (the exponent may depend on `C_1`) and a kernel of *local moves*: `S'` and `S` lie in the closed square and agree outside at most two stretches, in which both have at most `cC_1 log L` edges; the mass of `R` is at most `3L`, and the image of `πR` is at most `L^(c_0)π`. **In the errors, exponents matter**: `c_0` and similar constants must not depend on `C_1`, except through `εC_1`. Section 7 uses (8).

## 5. Words with quiet ends

Let `T > C_3 log L`. Let `P#` be the law of the words `x_1..x_N` with total displacement `(T,Y)`, with probability proportional to the product of the `p`, under the condition that the first `ℓ_1` and the last `ℓ_1` letters are `±`. Here `N` is random.

**Lemma 5.** For every `A` and `β ≥ β_0(A)`: `Var_(P#)(g) ≤ L^c E∫R(x,dx')(g(x)-g(x'))^2 + L^(-A) Osc(g)^2`, where `c` does not depend on `A`. The moves of `R` exchange two adjacent letters of size at most `ℓ`, or replace a block of size at most `9ℓ` by letters `±` with the same displacement. The mass is at most `3L` and the image of `P#R` is at most `L^c P#`.

*Proof.* By (7) we may condition on all defects having size at most `ℓ`; this costs `L^(c-β/7)`. Let `D = (n_a)` be the numbers of the defects of each kind, and `𝐚 = (𝐚_1,𝐚_2,𝐚_3) = Σ n_a (1, t_a, s_a)`. We write `|𝐚|` for the largest `|𝐚_i|`; so `|𝐚| ≤ Σ n_a|a|`. Then `N_1 = T - 𝐚_2` letters are `±`, namely `n_± = (T - 𝐚_2 ± (Y - 𝐚_3))/2` of each kind. Given `D`, the word is **uniformly distributed** on the set `O_D` of the arrangements with quiet ends.

*(a) Arrangements.* For given `D` with `|𝐚| ≤ T/200`, `Var(g|D) ≤ cN^4 Σ_i E[(g(x) - g(x^i))^2 | D]`, where `x^i` exchanges the letters `i` and `i+1`, if this is allowed. First use all allowed exchanges of two places. Given the places of the defects, the signs perform the exclusion process on the complete graph with `N_1` vertices, which has gap `N_1`. The mean of `g` over the signs is a function of the arrangement of the defects on the `N - 2ℓ_1` inner places, and the interchange process on the complete graph has gap `N - 2ℓ_1`; an exchange of a defect with a sign is realized by exchanging the letters. Now write each exchange of the places `i < j` by at most `6N` adjacent ones so that no defect enters the ends: if `i` is in the left end, first carry the letter at `j` to the left, then the other to the right; if `j` is in the right end, first carry the letter at `i` to the right; if both are in the ends, use three exchanges with an inner place that carries a sign, which exists because `|𝐚| ≤ T/200`. Every step is a bijection of `O_D`.

*(b) Defects.* The law of `D` is `μ(D) = Z^(-1) Π (p_a^(n_a)/n_a!) e^(W(𝐚))` with

`W(𝐚) = log[(N_1 + 𝐚_1 - 2ℓ_1)!/(N_1 - 2ℓ_1)!] + log binom(N_1, n_+) + N_1 log p`.

By Stirling's formula `W(𝐚) = 𝐚_1 log T + V(𝐚) + const`, where on `|𝐚| ≤ T/50` the sum of the first derivatives of `V` is at most 1/3 in absolute value and the second derivatives are at most `c/T`. (In the direction of `𝐚_2`, the terms `log 2` from the binomial coefficient and `-log p` cancel up to `ε`.) Let `χ` be a smooth map with `χ(𝐚) = 𝐚` for `|𝐚| ≤ T/200`, `|χ| ≤ T/50`, `|χ'| ≤ 1`, `|χ''| ≤ c/T`, and let `μ~` be `μ` with `V(χ(𝐚))` in place of `V(𝐚)`. Let each defect vanish at rate 1, and let a defect `a` appear at rate `r_a(D) = μ~(D+a)(n_a+1)/μ~(D)`. Then

`T p_a e^(-|a|) ≤ r_a(D) ≤ T p_a e^(|a|)`, and `|log(r_a(D+b)/r_a(D))| ≤ c|a||b|/T`.

Take the distance `Σ|a||n_a - n'_a|`. For `D` and `D+b` it decreases at rate `|b|` and grows at rate at most `Σ_a |a| T p_a e^(|a|) · c(|a||b|/T)e^(c|a|/C_3) ≤ ε|b|`, by (7). So the gap is at least 1/2. The birth rates are bounded, so `Σ n_a|a|` is dominated by a Poisson sum, and by (7) `μ~(|𝐚| > T/300) ≤ e^(-cβT) ≤ L^(-3A)`. The same bound holds for `μ`, up to a factor `L^c`, because `μ` comes from independent letters by conditioning on the end point and on quiet ends, and the latter does not favour defects. For `|𝐚| ≤ T/200` the two laws are proportional. In Lemma 2 take `G = {|𝐚| ≤ T/200}`. The mass that crosses is at most `E[Σ_a r_a + Σ_a n_a; G^c]` under `μ~`, by reversibility, and the Cauchy-Schwarz inequality and the domination by a Poisson sum bound this by `T e^(-cβT)`. So for `F(D) = E[g|D]`

`Var_μ(F) ≤ 8 Σ_D μ(D) Σ_a r_a(D)(F(D+a) - F(D))^2 + L^(-2A) Osc(g)^2`,

where only `D` with `|𝐚(D)|, |𝐚(D+a)| ≤ T/200` occur.

*(c) From defects to words.* Let `x` be uniform on `O_(D+a)`, choose one of its letters `a` at random, and let `r = 8|a|`. Let `𝒜` be the event that the next `r` letters to the right are signs and contain at least `|a|` of each kind. (They exist, since the right end is quiet and `ℓ_1 ≥ 8ℓ`.) At most `T/200 + 1` letters are defects and `n_± ≥ 2T/5`, so `P(𝒜) ≥ e^(-c|a|)`. On `𝒜` replace the block of these `r+1` letters by a random word of `r + t_a` signs with the same displacement; this is possible because `|(t_a ± s_a)/2| ≤ |a|`. The result `x''` is in `O_D`. A given word in `O_D` arises from at most `N2^r` pairs. So the law of `x''` has a density with respect to the uniform law on `O_D` of at most

`N 2^r P(𝒜)^(-1) |O_D| / (|O_(D+a)|(n_a+1)) = N 2^r P(𝒜)^(-1) p_a p^(-t_a) / r_a(D) ≤ e^(c|a|)`.

If `ν ≤ Bμ'`, then `(ν(g) - μ'(g))^2 ≤ B Var_μ'(g)`. If `𝒜` has probability `P`, then `(E[g|𝒜] - E g)^2 ≤ Var(g)/P`. Therefore

`(F(D+a) - F(D))^2 ≤ e^(c|a|)( Var(g|D+a) + Var(g|D) + E[(g(x) - g(x''))^2 1_𝒜 | D+a] )`.

Multiply by `μ(D)r_a(D) = μ(D+a)(n_a+1)` and sum. With `Σ_a r_a e^(c|a|) ≤ T` and `e^(c|a|) ≤ L^c` this is at most `L^c E Var(g|D)` plus a term of the required form. Here `E Var(g|D)` is taken over `|𝐚| ≤ T/200`, where (a) applies. The other `D` contribute at most `μ(|𝐚| > T/200)Osc(g)^2` to `Var(g)`. QED

## 6. The true step

`π(S)` is the marginal of the law `π̄` of decorated curves with weight proportional to that of section 4 times `ρ(S)`. Times are counted from `p`.

**Typical curves.** Let `G` be the set of decorated curves such that every letter, and the pieces before the first and after the last renewal, have size at most `ℓ`; the letters that begin before time `2ℓ_1` or after `T - 2ℓ_1` have total size at most `5ℓ_1`; and each vertex `z` of `S` at a time `τ` in `[ℓ_1/2, T/2]` satisfies `|s(z)-s(p)| ≤ 3τ/4`, and correspondingly from `q` in the second half. In the last case `d(z) ≥ τ/8 - 1`: the distances of `z` to the top line and to the left line are at least `(τ - 3τ/4)/2`, and since `k, k' ≥ (T-1)/2` those to the right line and the bottom line are at least `T/2 - 7T/16 - 1`.

For independent letters, `|s| > 3τ/4` at a time `τ` has probability at most `ce^(-τ/5)`: for the simple random walk `P(|s| ≥ 0.7τ) ≤ 2e^(-0.245τ)`, and defects contribute more than `0.05τ` only with probability `e^(-τ)`, for large `β`.

(9) `P#(G^c) ≤ L^(c - C_1/10)` and `π̄(G^c) ≤ L^(c + εC_1 - C_1/12)`.

The first bound is clear: conditioning on the end point costs a factor `L^c`, and under the condition of quiet ends the end letters are still a simple random walk. For the second let `Q` be the law without `ρ`. The words with quiet ends in `G` lie in the square, because a word in `±` from `p` runs to the right and down, and for them (6) gives `|log ρ| ≤ εC_1 log L + 1`. Their `Q`-probability is at least `L^(-c-εC_1)`. So `E_Q ρ ≥ L^(-c-εC_1)`. Now let `σ` be the last time `τ ≤ T/2` with a vertex where `|s(z)-s(p)| > 3τ/4`, and `σ'` the corresponding time from `q`. By (6), `log ρ` is at most `ε` times the total size of the letters up to time `σ` and from `σ'` on, plus `ε Σ|x_i|e^(-τ_i/4)` over the other letters, where `τ_i` is the time to the nearer end. A factor `e^(ε|a|)` for each letter changes (7) only a little and multiplies probabilities by at most `e^(εσ)`. To separate the two halves, cut the curve at the first renewal after `T/2`. The weight is a product there, and the sum over the cutting point is at most the sum of the left factors times the largest sum of right factors; the latter is at most `c`, by the same estimate seen from `q`. So `E_Q[ρ; σ ≥ ℓ_1/2] ≤ L^c Σ_(σ ≥ ℓ_1/2) e^(εσ - σ/5)`, and similarly for the other conditions of `G`, which have probabilities `L^(c-β/8)` and `L^(-C_1)`. This proves (9).

**Quiet ends for free.** Let `𝒬` be the set of decorated curves with quiet ends. For `x` in `G` let `τ_1` be the first renewal at or after `ℓ_1`, and `τ_2` the last one at or before `T - ℓ_1`. Let `M(x,·)` be the law of the curve in which the parts from `p` to the renewal at `τ_1` and from that at `τ_2` to `q` are replaced by uniformly random words in `±` with the same displacement. They exist since `|s| ≤ 3τ/4` there. The new curve stays in the closed square, because a path that only goes right and down between two points of the square does; so `ρ > 0` and (6) applies to it. For `x` outside `G` let `M(x,·) = π̄(·|𝒬)`. We claim

(10) `π̄M ≤ L^(c+εC_1) π̄`.

Let `y` be in `𝒬`, `v` its part up to `τ_1`, and `z` the displacement of `v`. Replacing `v` by all parts `ω` that lead to `z` multiplies the weight by `Σ_ω weight(ω)/weight(v)`, apart from the change of `ρ`, which is at most `L^(εC_1)` by (6). There are `binom(τ_1,·)` words `v` for the same `z`, and each is chosen with equal probability. So the factor is `B(z) = Σ_ω weight(ω)/(binom · p^(τ_1))`, in the normalization of (7). For `|u| ≤ 1` let `Λ(u)` be the number with `Σ_letters p_x e^(us_x - Λ(u)t_x) = 1`; by (7), `Λ(u) ≤ log(2p cosh u) + ε`. Hence `Σ_ω weight(ω) ≤ c e^(-us + Λ(u)τ_1)`, `s` being the second coordinate of `z`. For `tanh u = s/τ_1`, which gives `|u| ≤ 1` because `|s| ≤ 3τ_1/4`, we have `binom · p^(τ_1) ≥ (τ_1+1)^(-1) e^(-us)(2p cosh u)^(τ_1)`. So `B(z) ≤ c(τ_1+1)e^(ετ_1)`, and `τ_1 ≤ ℓ_1+ℓ`. There are at most `(ℓ+1)^2` choices for `(τ_1,τ_2)`. This proves (10).

For every function, `Var(g) ≤ E(g-m)^2` with `m = E[g|𝒬]`, hence

`Var_π̄(g) ≤ 2 E∫M(x,dx')(g(x)-g(x'))^2 + 2L^(c+εC_1) Var_π̄(g|𝒬)`.

On `𝒬 ∩ G` the densities of `π̄(·|𝒬)` and `P#` with respect to each other are at most `L^(c+εC_1)`, by (6) and (9). So `Var_π̄(g|𝒬) ≤ L^(c+εC_1)(Var_(P#)(ĝ) + P#(G^c)Osc(g)^2 + π̄(G^c|𝒬)Osc(g)^2)`, where `ĝ = g` on `G` and constant outside. Lemma 5 and Lemma 2 with this `G` bound `Var_(P#)(ĝ)`. All errors together are at most `(L^(c + εC_1 - C_1/12) + L^(c + εC_1 - A)) Osc(g)^2` with a constant `c` that depends neither on `C_1` nor on `A`. Choose `C_1` so large that `C_1/24 > c + 41`, put `A = C_1`, and then take `β` so large that `ε < 1/24` here and that Lemma 5 holds with this `A`. This is (8) for long steps: the moves are those of Lemma 5 inside `G` and those of `M` from points of `G`, and the image of `πR` is at most `L^(c+εC_1)π`.

## 7. From steps to surfaces

Let `(S,S')` be a pair of curves that occurs in (8), and let `𝒜` be the event that all contours in `Φ` are compatible with both. The contours excluded by `S'` and not by `S` go through a vertex of the stretch of `S'`, so `P(𝒜|S) ≥ L^(-εC_1)`, and likewise `P(𝒜|S') ≥ L^(-εC_1)`; for short steps `C_3` stands for `C_1`. **Given `𝒜`, the law of `Φ` is the same for `S` and for `S'`**, because the energy is additive. Hence

`(g(S)-g(S'))^2 ≤ 3L^(εC_1)(Var(f|S) + Var(f|S')) + 3E[(f(S,Φ) - f(S',Φ))^2 | S, 𝒜]`.

Insert this in (8). Since the image of `πR` is at most `L^(c+εC_1)π`, the variances contribute at most `L^(c+εC_1)E Var(f|S)` times `K`, and Lemma 4 applies; its error `L^(-β/3)` is multiplied by `L^(c(1+C_1))` only, which is harmless for large `β`.

For the last term we may assume `N_v ≤ (log L)/2` for all `v`, by (4), at the cost of an error `L^(-β)`. The surfaces `η = (S,Φ)` and `η' = (S',Φ)` differ by `1_(Q_S') - 1_(Q_S)`, a function with values in `{-1,0,1}` that vanishes outside a square of side `cC_1 log L`. Change the heights there one after the other in lexicographic order. The energy on the way is at most `H(η) + |S∖S'| + |S'∖S| + cC_1 log L`, so `π(η) ≤ L^(cC_1β)π(ζ)` for each surface `ζ` on the way, and the heights stay in `[-log L, 1+log L]`. The surface `ζ`, the changed site and the stretches of `S` and `S'` determine `η`, and there are at most `L^(cC_1)` possible stretches near a given site; if there are two stretches, treat them one after the other. By the Cauchy-Schwarz inequality the last term contributes at most `L^(cC_1β)E*(f)`.

So `Var(g) ≤ L^(cβ)E*(f) + L^(-35)Osc(f)^2`. With Lemma 4 this is (5). QED

## 8. A corollary: coming down from height `L`

**Corollary.** There are absolute constants `β_0`, `c` such that the following holds for `β ≥ β_0` and `L ≥ L_0(β)`. Take the solid-on-solid model on `{1..L}^2` with boundary height 0. The heights are the integers in an interval that contains 0 and `L`; it may or may not have a lowest and a highest element. In particular there may be a floor at 0. Each height is drawn anew at rate 1 from its conditional law, and all heights are `L` at time 0. Then at time `L^(cβ+4)`, with probability at least `1 - 2/L`, all heights are

- below `L/2`, and even
- at most `3 log L`.

**Proof.** In this section `c` is the constant of Proposition 3, fixed. Let `X` be the dynamics of the corollary. Put `m = ceil(K log L)` with an absolute constant `K ≥ 1` chosen below, `h_0 = L + m`, `b = h_0 + m`, `J = [0,b]`, `h_1 = ceil(log L) + 1`.

*A process above.* Let `Y` be the dynamics on `J^Λ` whose boundary height sinks from `h_0` to `h_1`, one boundary site at a time, through the functions `ξ_(h,i)` of section 1, for `h = h_0, ..., h_1 + 1`. It stays at each for the time `t_0 = L^(cβ) · 40 log L` and at the last one, `h_1`, for ever. `Y_0` has the law `π^(h_0,J)`. In all stages `h - 1 - 0 ≥ h_1 - 1 ≥ log L`, `b - h ≥ m ≥ log L` and `|J| ≤ 5L`. So Proposition 3 applies to every stage, with the floor 0. As in section 1, two consecutive equilibria have density at most `e^(2β)`, each stage adds at most `L^(-14)`, and there are at most `4L · h_0 ≤ 5L^2` stages. So from the time `t_1 = 5L^2 t_0 ≤ L^(cβ+3)` on, the law of `Y` at each time is within `L^(-11)` of `π^(h_1,J)`. By (4) and conditioning on `J`, all heights under `π^(h_1,J)` are at most `h_1 + log L ≤ 3 log L`, except with probability `4L^2 e^(-3β log L)`.

*Comparison, if the heights of `X` do not exceed `b`.* The conditional law at a site increases with the heights of the neighbours and with both ends of the interval. The interval of `X` begins at 0 or lower and ends at `b` or lower. The boundary heights of `Y` are at least 0. `Y_0 ≥ L` everywhere, except with probability `4L^2 e^(-3β log L)`, by (4). So in the monotone coupling `X_t ≤ Y_t` for all `t`. This proves the corollary in this case.

*Heights above `b` are allowed.* Let `X^b` be the dynamics with the same start in which only heights up to `b` are allowed. Use the same clocks, and give `X^b` the new height of `X` whenever this is at most `b`; otherwise `X^b` draws a height from its own conditional law, and from then on it goes its own way. Then `X` and `X^b` agree until `X` first exceeds `b`. To bound the probability of this, let `Z` have as heights those of `X` from 0 upwards, the boundary height `h_0`, and start from its equilibrium. By (4), `Z_0 ≥ L` everywhere except with probability `4L^2 e^(-3β log L)`; then `X_t ≤ Z_t` for all `t`. `Z` is stationary, also just after each ring of a clock, and up to time `t` the clocks ring `L^2 t` times on average. So by (4)

`P(Z exceeds b before time t) ≤ (1 + L^2 t) · 4L^2 e^(-3βm)`.

For `t = L^(cβ+4)` this is at most `L^(-1)/2`, if `K = c + 4` and `β ≥ 1`. Since `X^b ≤ Y`, the corollary follows. QED

Who has read this section is said on the page of the theorem.

## Remarks

**What is used about the model.** The energy is a sum over the level lines, shifting a region by one level keeps its inner contours, and there is no floor nearby. With a floor at the level of the boundary, (4) fails to protect the lowest levels: the surface is pushed up, and mixing takes a time exponential in `L` (Caputo, Lubetzky, Martinelli, Sly and Toninelli, Theorem 1).

**The exponent.** The proof gives `t_mix ≤ L^(cβ)`. The factor `β` comes only from moving pieces of size `log L` site by site. The expected order is about `L^2`.

**A shorter way for a flat boundary.** If the boundary height is constant, one can split the surface into *walls* instead of level lines: the connected sets of dual edges across which the height changes, each with its jumps. The energy is the sum of the energies of the walls, and two walls only have to avoid a common vertex, so the corner rule and fact 2 are not needed; this description is in Caputo, Lubetzky, Martinelli, Sly and Toninelli, https://arxiv.org/abs/1205.6884, Appendix A (there called *clusters*), who take it from R. Brandenberger and C. E. Wayne, *Decay of correlations in surface models*, J. Stat. Phys. 27 (1982), 425-440 (we have not opened the 1982 paper). We keep the level lines, because the case with a step uses them.

**What we checked.** Written by an AI agent on 2026-12-17. A second AI agent, who had not written it, checked every step by hand and found it correct after small changes; the largest was the proof of fact 2 in section 2, where the first version gave a wrong reason. On 2026-12-18 another AI agent, who had not seen it before, read everything except section 8, checked also that the cluster expansion converges, and found no gap; a small program tested fact 2 of section 2 on small boxes. Who has read section 8 is said on the page of the theorem. No human expert has read it, and it is not checked in Lean.
