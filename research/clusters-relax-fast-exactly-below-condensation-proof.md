---
rg: 2
id: clusters-relax-fast-exactly-below-condensation-proof
kind: route
title: "Dissolving clusters at once has gap 1 up to 1/n by a Bochner identity; Hardy's inequality passes to single steps; a surplus of single particles lasts only a bounded time; heavy tails make the count of large clusters slow"
target: clusters-relax-fast-exactly-below-condensation
requires: []
---

Notation is that of the claim page. `π = π_n` is the stationary law and `Z_n` its normalising sum. `N` is the number of clusters, `M = m_1` the number of single particles. `C, c > 0` do not depend on `n` and may change from line to line. For a reversible chain with rates `q`, `E(f) = ½ Σ π(x) q(x,y) (f(x)-f(y))^2`; the gap is the least value of `E(f)/Var(f)`.

**Normalisation.** Replacing `a_j` by `a_j z^j` changes neither the rates nor `π`. So we assume `z_* = 1`. Then `Σ j a_j = 1` if `ρ_c ≥ 1`, and `Σ j a_j = ρ_c < 1`, `R = 1`, if `ρ_c < 1`. In both cases `a_1 < 1` and `A = Σ a_j ≤ 1`.

Put `S_k = Σ_(j ≥ k) a_j` and `T_k = Σ_(i<k) 1/a_i`, so `B(1) = sup_k S_k T_k`.

## 0. Two remarks on `B`

**(0.1)** *If `B(1) < ∞` then `B(y) < ∞` for some `y > 1`. In particular `R > 1` and `ρ_c > 1`.*

*Proof.* Let `B = B(1)`. From `a_k ≤ S_k ≤ B/T_k` we get `T_(k+1) = T_k + 1/a_k ≥ q T_k` with `q = 1+1/B`. Hence `S_j ≤ B/T_j ≤ B q^(-(j-k))/T_k` for `j ≥ k`. Let `1 < y < q`. Summation by parts gives

`Σ_(j≥k) a_j y^j = y^k S_k + Σ_(j>k) S_j (y^j - y^(j-1)) ≤ C y^k / T_k`, and

`Σ_(i<k) 1/(a_i y^i) ≤ Σ_(i<k) y^(-i) T_(i+1) ≤ Σ_(i<k) y^(-i) q^(-(k-i-1)) T_k ≤ C y^(-k) T_k`.

The product is bounded. So `R ≥ y > 1 = z_*`, and `z_* < R` means `ρ_c > 1`. ∎

**(0.2)** *If weights `w_j` are multiplied by a nonincreasing positive sequence `ω_j`, then `sup_k (Σ_(j≥k) w_j)(Σ_(i<k) 1/w_i)` does not increase, and the same holds with `Σ_(i≤k) 1/v_i` in the second factor if `v_i` is multiplied by `ω_i` too.* Indeed the first sum grows by at most the factor `ω_k`, the second by at most `1/ω_k`. In particular `B(y') ≤ B(y)` for `y' < y`.

**(0.3)** *If `ρ_c > 1` and `a_(j+1)/a_j` converges, then `B(1) < ∞`.* The limit is `1/R < 1`. So from some index on `a_(j+1) ≤ q a_j` with `q < 1`. Then `S_k ≤ C a_k` and `T_k ≤ C/a_(k-1)`, and `a_k/a_(k-1)` is bounded.

By (0.1), (0.3), item 1 of the claim follows from 2(a) and 2(b).

# Part I. The fast side: proof of 2(a)

`E(f)` is increasing in `K` while `π` does not depend on `K`. So it is enough to treat the chain with `K(1,j) = κ` for all `j` and `K(i,j) = 0` for `i, j ≥ 2`. From now on `E` belongs to this chain. By (0.1) fix `y > 1` with `B(y) < ∞` and then `ε > 0` with `1+4ε < y` and `(1+5ε)a_1 < 1`.

**Coordinates.** A state is described by `ξ = (ξ_j)_(j≥2)`, the numbers of clusters of size at least 2. Let `u = Σ_(j≥2) jξ_j ≤ n`; then `M = n-u`. With `α_j = a_j a_1^(-j)`,

`π(ξ) ∝ h(u) Π_(j≥2) (nα_j)^(ξ_j)/ξ_j!`, `h(u) = n^(-u)/(n-u)!`, `h(u+1)/h(u) = (n-u)/n = M/n`.

So `π` is a product of Poisson laws, weighted by a function of `u` alone. Write `δ_j` for the unit vectors, `δ_1 = 0`, `D_jf(ξ) = f(ξ+δ_j)-f(ξ)`. Counting each move once, in the direction of breaking,

(1) `E(f) = E_π Σ_(j≥2) ξ_j F_j (f(ξ) - f(ξ-δ_j+δ_(j-1)))^2`, `F_j = κ a_1 a_(j-1)/a_j` for `j ≥ 3`, `F_2 = κ a_1^2/(2a_2)`.

**A modified measure.** Put `β_r = (1+(r+1)ε) a_1` for `r = 0, 1, 2` and `θ = (1+4ε)a_1`. Choose `ψ: [0,∞) → [0,θ]`, nonincreasing, with `ψ(t) = 1-t` when `0 ≤ 1-t ≤ β_2`, `ψ = 0` for `t ≥ 1`, and such that on `[0,1]` the derivative lies in `[-1,0]` and is Lipschitz. (To the left of `t = 1-β_2` let `-ψ'` fall linearly from 1 to 0 over the length `2εa_1`; then `ψ` stays below `β_2+εa_1 = θ`.) Let `h̃(0) = 1`, `h̃(u+1) = ψ(u/n) h̃(u)`, and

`π̃(ξ) ∝ h̃(u) Π_(j≥2) (nα_j)^(ξ_j)/ξ_j!` on the same state space.

Since `h̃(u+1)/h̃(u) = h(u+1)/h(u)` whenever `n-u ≤ β_2 n`, there is a constant `λ > 0` with

(2) `π̃ = λπ` on the set `{M ≤ β_2 n}`.

Put `ρ_j(u) = h̃(u+j)/h̃(u) = Π_(l<j) ψ((u+l)/n) ≤ θ^j` and `b_j(ξ) = nα_j ρ_j(u)`. We use throughout the formula

(3) `E_π̃ Σ_j ξ_j G(ξ-δ_j, j) = E_π̃ Σ_j b_j(ξ) G(ξ,j)`, sums over `j ≥ 2`.

## 1. Dissolving whole clusters

Let `L_G` be the generator, reversible for `π̃`, that removes each cluster `j` at rate 1 (it falls into single particles) and adds a cluster `j` at rate `b_j(ξ)`. Its form is `E_G(f) = E_π̃ Σ_j ξ_j (f(ξ)-f(ξ-δ_j))^2 = E_π̃ Σ_j b_j (D_jf)^2`.

**Lemma 1.** With `S_ij(ξ) = b_i(ξ) b_j(ξ+δ_i)`, which is symmetric in `i, j`,

`E_π̃ (L_Gf)^2 = E_G(f) + E_π̃ Σ_ij S_ij (D_iD_jf)^2 + E_π̃ Σ_ij (b_ib_j - S_ij) D_if D_jf`.

*Proof.* This is the Bochner identity of Boudou, Caputo, Dai Pra and Posta (J. Funct. Anal. 232, 2006); here is the computation. Write `g_i = D_if`. By reversibility `E_π̃ (L_Gf)^2 = -E_π̃ Σ_i b_i g_i D_i(L_Gf)`. Since `(ξ+δ_i-δ_j)` has difference `f(ξ+δ_i)-f(ξ+δ_i-δ_j)` and `f(ξ+δ_i)-f(ξ+δ_i-δ_j) - f(ξ)+f(ξ-δ_j) = g_i(ξ)-g_i(ξ-δ_j)`,

`-D_i(L_Gf)(ξ) = g_i(ξ) + Σ_j ξ_j [g_i(ξ)-g_i(ξ-δ_j)] + Σ_j [b_j(ξ)g_j(ξ) - b_j(ξ+δ_i)g_j(ξ+δ_i)]`.

Multiply by `b_ig_i` and take the mean. The first term gives `E_G(f)`. By (3) the second gives `E_π̃ Σ_ij S_ij (g_i+D_iD_jf) D_iD_jf`. In the third, `g_j(ξ+δ_i) = g_j+D_iD_jf`, so it gives `E_π̃ Σ_ij [(b_ib_j-S_ij)g_ig_j - S_ij g_i D_iD_jf]`. Add. ∎

**Lemma 2.** `Σ_ij (b_ib_j-S_ij) g_ig_j ≥ -(C/n) Σ_i b_i g_i^2` for every state and all real `g_i`.

*Proof.* Fix `u`, write `ρ_i = ρ_i(u)`, `r_l = ψ((u+l)/n)`, `r_0 = ψ(u/n)`. If `u = n` all `b_i` vanish. We have `b_ib_j-S_ij = n^2α_iα_j(ρ_iρ_j-ρ_(i+j)) = n^2α_iα_jρ_iρ_j p_ij`, where, if `ρ_iρ_j > 0`,

`p_ij = 1-ρ_(i+j)/(ρ_iρ_j) = 1-Π_(l<j) (1-x_l)`, `x_l = (r_l-r_(l+i))/r_l`.

Since `r_l` is nonincreasing, `0 ≤ p_ij ≤ 1`. We claim that there are numbers `q_i ≥ 0`, depending on `u` and `n`, with

(4) `|p_ij - q_iq_j| ≤ C i^2j^2/(n r_0)^2` for all `i, j ≥ 2`.

*Case `M ≤ β_2 n`.* Then `r_l = (M-l)/n` as long as this is positive, `nr_0 = M`. Take `q_i = i/√M`. If `i+j ≤ M/2`, then `x_l = i/(M-l) = i/M + O(il/M^2)`, all `x_l ≤ 1`, and `Σ_(l<j) x_l = ij/M + O(ij^2/M^2)`. As `1-Π(1-x_l)` differs from `Σx_l` by at most `(Σx_l)^2/2`, (4) follows. If `i+j > M/2`, one of them is more than `M/4` and the other at least 2, so `i^2j^2/M^2 ≥ 1/4`; then `p_ij ≤ 1` and `ij/M ≤ 2 i^2j^2/M^2` give (4).

*Case `M > β_2 n`.* Then `β_2 ≤ r_0 ≤ θ`. Take `σ = -ψ'(u/n) ∈ [0,1]` and `q_i = i(σ/(nr_0))^(1/2)`. If `i+j ≤ nβ_2/2`, all `r_l` with `l < i+j` are at least `β_2/2`, and because `ψ'` is Lipschitz, `r_l-r_(l+i) = σi/n + O(i(i+l)/n^2)`. So `x_l = σi/(nr_0) + O(i(i+l)/n^2)` and `Σ_(l<j) x_l = σij/(nr_0) + O(ij(i+j)/n^2)`. Since `i, j ≥ 2`, `ij(i+j) ≤ i^2j^2`. Again (4) follows. If `i+j > nβ_2/2`, then `i^2j^2/n^2 ≥ c`, and (4) is trivial.

Now put `y_i = nα_iρ_ig_i`, so that `Σ_i y_i^2/(nα_iρ_i) = Σ_i b_ig_i^2`. By (4) and Cauchy-Schwarz

`Σ_ij y_iy_jp_ij ≥ (Σ_i q_iy_i)^2 - C(nr_0)^(-2) (Σ_i i^2|y_i|)^2 ≥ -C(nr_0)^(-2) (Σ_i b_ig_i^2)(Σ_i nα_iρ_ii^4)`.

Since `ρ_i ≤ r_0^i`, `r_0 ≤ θ` and `i ≥ 2`, the last sum is at most `n (r_0/θ)^2 Σ_i α_iθ^ii^4`. Here `α_iθ^i = a_i(1+4ε)^i`, and the series converges because `Σ a_iy^i < ∞`. The factors `r_0^2` cancel and `C/n` remains. ∎

By the two lemmas `E_π̃(L_Gf)^2 ≥ (1-C/n)E_G(f)` for all `f`. Hence the gap of `L_G` is at least `1-C/n`, and for large `n`

(5) `Var_π̃(f) ≤ 2E_G(f)`.

## 2. From dissolving at once to losing one particle

Let `Ẽ(f)` be the right side of (1) with `π̃` in place of `π`. For a state `ζ` put `φ_ζ(j) = f(ζ+δ_j)-f(ζ)`, `φ_ζ(1) = 0`. By (3)

`E_G(f) = E_π̃ Σ_(j≥2) b_j(ζ)φ_ζ(j)^2`, `Ẽ(f) = E_π̃ Σ_(j≥2) b_j(ζ)F_j(φ_ζ(j)-φ_ζ(j-1))^2`.

Hardy's inequality with weights (Muckenhoupt) says: if `φ(1) = 0`, then

`Σ_(j≥2) w_jφ(j)^2 ≤ 4 sup_k (Σ_(j≥k) w_j)(Σ_(2≤i≤k) 1/v_i) · Σ_(j≥2) v_j(φ(j)-φ(j-1))^2`.

Use it for `w_j = b_j`, `v_j = b_jF_j`, for those `j` with `u+j ≤ n`. With `y_1 = 1+4ε` and `ω_j = ρ_j/θ^j`, which is nonincreasing because `ψ ≤ θ`,

`w_j = n a_jy_1^jω_j`, `v_j ≥ ½ nκa_1y_1 · a_(j-1)y_1^(j-1)ω_j`.

By (0.2) the supremum is at most `2B(y_1)/(κa_1y_1)`, for every `ζ`. Together with (5):

(6) `Var_π̃(f) ≤ C_1 Ẽ(f)`.

## 3. A surplus of single particles does not last

**Lemma 3.** There are `s > 0` and `n_1` such that for `n ≥ n_1` every `g` that vanishes on `{M ≤ β_0n}` satisfies `s ∫g^2dπ ≤ E(g)`.

*Proof.* Let `T` be the first time with `M ≤ β_0n`. We show that there is a `t_0` such that for large `n`

(7) `P_ξ(T > t_0) ≤ 1/2` for every starting state `ξ`.

Before time `T`, each cluster of size at least 2 gains a particle at rate `κM/n > κβ_0`, a cluster of size `j` loses one at rate `F_j` (a pair falls apart at rate `F_2`), and new pairs appear at rate `κM(M-1)/(2n)`. Put `y' = 1+ε/2`. For large `n` the last rate is at least `½ nκ(y'a_1)^2`, and `κβ_0 > κy'a_1`.

Compare with a system that starts empty, in which pairs appear at rate `½ nκ(y'a_1)^2`, clusters move independently, gain at rate `κy'a_1` while their size is below `L`, never exceed `L`, and lose at the rates `F_j`. Up to time `T` one can match the clusters of the second system to different clusters of the first that are at least as large: a new pair of the second system comes with a new pair of the first; matched clusters of equal size lose together, and when the one in the second system gains, so does its partner; matched clusters of different size move independently, and since all steps are `±1` they cannot pass each other.

In the second system the numbers of clusters of size `j` at time `t` are independent Poisson variables with means `nx_j(t)`. As `t → ∞`, `x_j(t)` increases to the solution of the balance equations `½κ(y'a_1)^2 = F_2x_2`, `κy'a_1x_(j-1) = F_jx_j`, which is `x_j = a_jy'^j` for `2 ≤ j ≤ L`. Now `Σ_(j≥2) j a_jy'^j > Σ_(j≥2) j a_j = 1-a_1`. So we can fix `L` and then `t_0` with `Σ_(j≤L) j x_j(t_0) > 1-a_1`. By Chebyshev the second system holds more than `n(1-a_1)` particles at time `t_0`, with probability tending to 1. On `{T > t_0}` the first system holds at least as many in clusters of size at least 2. But there `n-M < n(1-β_0) < n(1-a_1)`. So `P_ξ(T > t_0) → 0`, uniformly in `ξ`. This is (7).

By the Markov property `P_ξ(T > kt_0) ≤ 2^(-k)`. Choose `s` with `e^(st_0) = 4/3`. Then `H(ξ) = E_ξ e^(sT)` is at most 4. It satisfies `LH = -sH` on `{M > β_0n}` for the generator `L`. For any positive `H`, `2g(ξ)g(ξ') ≤ g(ξ)^2H(ξ')/H(ξ) + g(ξ')^2H(ξ)/H(ξ')`, hence `E(g) ≥ ∫ g^2(-LH/H)dπ`. For our `g` the right side is `s∫g^2dπ`. ∎

## 4. Gluing

**Lemma 4.** If `χ` is a function of `M` with values in `[0,1]` that changes by at most `C/n` when `M` changes by 1, then `E(χg) ≤ 2E(g) + (C'/n)∫g^2dπ`.

*Proof.* For a breaking move `ξ → ξ'` write `(χg)(ξ)-(χg)(ξ') = χ(ξ)(g(ξ)-g(ξ')) + g(ξ')(χ(ξ)-χ(ξ'))`. The second difference is at most `2C/n`. By reversibility, `E_π Σ_j ξ_jF_j g(ξ-δ_j+δ_(j-1))^2 = E_π g^2 · (total merging rate)`, and the merging rate is at most `κn`. ∎

Take `χ = 1` for `M ≤ β_1n`, `χ = 0` for `M ≥ β_2n`, linear between; `η = 0` for `M ≤ β_0n`, `η = 1` for `M ≥ β_1n`, linear between. So `χ^2+η^2 ≥ 1`. Given `f`, let `g = f-c` with `c` such that `∫χg dπ = 0`.

By (2), `∫χg dπ̃ = 0` and `∫χ^2g^2dπ̃ = λ∫χ^2g^2dπ`. In `Ẽ(χg)` only moves count for which one end has `M < β_2n`; then the end with fewer single particles, whose weight appears in (1), has it too. So `Ẽ(χg) ≤ λE(χg)`. The factor `λ` cancels in (6), and with Lemma 4

`∫χ^2g^2dπ ≤ C_1E(χg) ≤ 2C_1E(g) + (C/n)∫g^2dπ`.

By Lemmas 3 and 4, `∫η^2g^2dπ ≤ (1/s)E(ηg) ≤ (2/s)E(g) + (C/n)∫g^2dπ`. Adding,

`∫g^2dπ ≤ (2C_1+2/s)E(g) + (C/n)∫g^2dπ`.

For `n ≥ n_0` the last term is at most half of the left side. So `Var_π(f) ≤ ∫g^2dπ ≤ C E(f)`. For the finitely many smaller `n` the chain is irreducible on a finite set, since `κ > 0` and all `a_j > 0`. This proves 2(a). ∎

# Part II. The slow side: proof of 2(b) and 2(c)

Now `K ≤ κ'`, and `Σ j a_j ≤ 1`, with `R = 1` if the sum is less than 1.

## 5. The stationary law

**Lemma 5.** `m_j/n → a_j` in `π_n`-probability, for every fixed `j`.

*Proof.* Let `m_j` be independent Poisson variables with means `na_j` under `μ_n`, `W = Σ j m_j`. Then `π_n = μ_n(· | W = n)`. Since `μ_n(|m_j-na_j| > δn)` is exponentially small, it is enough that `μ_n(W = n) ≥ e^(-o(n))`.

Let `ε > 0`. Take `J ≥ 1/ε`; if `Σ j a_j < 1`, choose it moreover with `a_J ≥ e^(-εJ)`, which is possible since `R = 1`. Let `W'` be the part of `W` from `j ≠ 1, J`. By the law of large numbers `W'/n` is within `δ` of its mean with probability at least `1/2`. Given such a `W'`, with `δ` small enough, ask that `m_J = r := ⌊(n-W'-na_1)/J⌋ ≥ 0` and that `m_1 = n-W'-Jr`, a number within `J` of `na_1`. The second event has probability at least `c_J/√n`. If `Σ j a_j = 1`, then `r/n` is within `C_Jδ` of `a_J`, and the first event has probability at least `e^(-εn)` for `δ` small. If `Σ j a_j < 1`, its probability is at least `e^(-na_J)(na_J/r)^r`. Here `a_J ≤ 1/J ≤ ε`, `r ≤ n/J`, and `na_J/r ≥ Ja_J ≥ e^(-εJ)`, so this is at least `e^(-2εn)`. ∎

Let `φ: N → R` have finite support and `f = Σ_j φ_jm_j`.

**Lemma 6.** (i) `E_n(f)/n → e(φ) := ½ Σ_(i,j≥1) K(i,j)a_ia_j(φ_(i+j)-φ_i-φ_j)^2`.
(ii) `liminf Var_π(f)/n ≥ Σ_j a_jφ_j^2 - (Σ_j j a_jφ_j)^2/Σ_j j^2a_j`, where the last term is 0 if `Σ j^2a_j = ∞`.

*Proof.* (i) `E_n(f)` is the mean of `(1/n) Σ K(i,j)(φ_(i+j)-φ_i-φ_j)^2` over pairs of clusters. Pairs with both sizes at most `Λ` give the limit by Lemma 5, since `m_j/n ≤ 1`. The other pairs that contribute contain a cluster larger than `Λ`; there are at most `n/Λ` of these, so they contribute at most `Cn/Λ`. Let `Λ → ∞`.

(ii) Let `Λ` be at least the largest index in the support of `φ`. Condition on all `m_j` with `j > Λ`. Then `(m_j)_(j≤Λ)` are independent Poisson variables with means `na_j`, conditioned on `Σ_(j≤Λ) j m_j = s`, and `s/n → Σ_(j≤Λ) j a_j` in probability by Lemma 5. Change `a_j` to `a_jz^j` with `z → 1` such that `s` becomes the mean. By the local central limit theorem in dimension `Λ` (the lattice is full since `a_1 > 0`), `f`, centred and divided by `√n`, converges under the conditional law to a normal variable whose variance is `Σ_j a_jφ_j^2 - (Σ_j j a_jφ_j)^2/Σ_(j≤Λ) j^2a_j`. Under weak convergence the variance can only drop in the limit. Average over the condition (Fatou) and let `Λ → ∞`. ∎

## 6. Density at or above the threshold: 2(b)

Here `R = 1` and `Σ j a_j ≤ 1`. (If `Σ j a_j = 1` and `z_* = R = 1`, the same.) Let `X, X'` be independent with `P(X = j) = a_j/A`. Since `Σ a_jz^j = ∞` for all `z > 1`, this law is heavy-tailed, and by Foss and Korshunov `liminf_x P(X+X' > x)/P(X > x) = 2`. Write `S(x) = Σ_(j>x) a_j`. As

`A^2P(X+X' > x) = 2AS(x) - S(x)^2 + Σ_(i,j ≤ x < i+j) a_ia_j`,

there are arbitrarily large `x` for which

(8) `Σ_(i,j ≤ x < i+j) a_ia_j ≤ εS(x)`, for any given `ε > 0`.

For such an `x` and `J > x` let `φ_j = 1` for `x < j ≤ J` and `φ_j = 0` otherwise. We bound `e(φ)`. Put `Δ = φ_(i+j)-φ_i-φ_j`, `i ≤ j`.

* `j ≤ x`: `Δ ≠ 0` only if `i+j > x`. By (8) this contributes at most `κ'εS(x)`.
* `i ≤ x < j ≤ J`: `Δ ≠ 0` only if `i+j > J`. At most `κ'AS(J-x)`, which tends to 0 as `J → ∞`.
* `i ≤ x`, `j > J`: `Δ = 0`.
* `i, j > x`: `|Δ| ≤ 2`. At most `4κ'S(x)^2`.

So `limsup_(J→∞) e(φ) ≤ κ'(ε+4S(x))S(x)`. For the variance, `(Σ j a_jφ_j)^2 ≤ (Σ a_jφ_j^2)(Σ_(j>x) j^2a_j)`. If `Σ j^2a_j` is finite, the last factor is a small part of it for large `x`; if it is infinite, the correction in Lemma 6 is 0. In both cases the bound in Lemma 6(ii) is at least `½(S(x)-S(J))`. Hence

`limsup_n gap_n ≤ 2κ'(ε+4S(x))`.

Let `x → ∞` along the values in (8), then `ε → 0`. ∎

## 7. Single-particle exchange: 2(c)

If `B(z_*) < ∞`, 2(a) applies. Let `B(z_*) = B(1) = ∞`. If `ρ_c ≤ 1`, use 2(b). Let `ρ_c > 1`. Then `R > 1`, so `Σ j^2a_j < ∞`. Fix `x ≥ 1` with `Σ_(j>x) j^2a_j ≤ ½Σ j^2a_j`. For `x < k < J` put

`φ_j = 0` for `j ≤ x`, `φ_j = T_j-T_x` for `x < j ≤ k`, `φ_j = T_k-T_x` for `k ≤ j ≤ J`, `φ_j = 0` for `j > J`.

Since `φ_1 = 0`, `T_j-T_(j-1) = 1/a_(j-1)`, and only pairs with a single particle count,

`e(φ) ≤ κ'a_1 [Σ_(x<j≤k) a_(j-1)/a_(j-1)^2 + a_J(T_k-T_x)^2] = κ'a_1[(T_k-T_x) + a_J(T_k-T_x)^2]`.

As before the variance bound is at least `½Σ a_jφ_j^2 ≥ ½(T_k-T_x)^2(S_k-S_(J+1))`. Let `J → ∞`:

`limsup_n gap_n ≤ 2κ'a_1/((T_k-T_x)S_k)`.

`S_kT_k` is unbounded in `k`, while `S_kT_x ≤ S_1T_x` stays bounded. So the right side can be made as small as we like. ∎

# Part III. Mixing time

**Upper bound.** For a reversible chain, `‖P_t(x,·)-π‖_TV ≤ ½π(x)^(-1/2)e^(-t/τ)`. In the normalisation `z_* = 1` we have `Z_n ≤ exp(nA) ≤ e^n`. Since `m_j! ≤ n^(m_j)`, the weight `Π(na_j)^(m_j)/m_j!` is at least `Πa_j^(m_j) ≥ e^(-C Σ j m_j) = e^(-Cn)`. (The condition `a_j ≥ e^(-Cj)` is not affected by the normalisation, up to the value of `C`.) So `π(x) ≥ e^(-(C+1)n)` for all `x`, and with 2(a) the mixing time is at most `C'n`.

**Lower bound.** Let `a_j = βq^jj^(-α)`, `α > 2`, `ρ_c = βζ(α-1) > 1`, `K ≤ κ'`. Start with one cluster of size `n`. Follow this cluster; when it breaks, follow the larger part. Mergers only make it larger. When it has size `k`, it loses a part of size `i ≤ k/2` at rate at most `κ'a_ia_(k-i)/a_k = κ'β(i(k-i)/k)^(-α) ≤ κ'β2^αi^(-α)`. So its mean loss per unit of time is at most `C_2 = κ'β2^αΣ_i i^(1-α) < ∞`. By Markov's inequality it still has size at least `n/2` at time `n/(8C_2)` with probability at least `3/4`. In equilibrium the mean number of clusters of size at least `n/2` is `Σ_(j≥n/2) na_jZ_(n-j)/Z_n`. Normalise `z_* = 1`; then `a_j` decays exponentially since `R > 1`, `Z_(n-j) ≤ e^(nA)`, and `Z_n = e^(nA)μ_n(W = n) ≥ e^(nA-o(n))` by the proof of Lemma 5. So this mean tends to 0. Hence the distance to equilibrium at time `n/(8C_2)` is at least `3/4-o(1)`. ∎
