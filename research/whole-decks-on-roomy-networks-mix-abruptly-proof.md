---
rg: 2
id: whole-decks-on-roomy-networks-mix-abruptly-proof
kind: route
title: "Low layers by comparison with independent cards, high layers by an energy bound that depends only on the shape"
target: whole-decks-on-roomy-networks-mix-abruptly
requires: []
---

## 0. Setting

`τ_ij` is the transposition of places `i` and `j`. For a symmetric matrix `Q` with nonnegative entries put

    L_Q = sum_{i<j} Q(i,j) (1 - τ_ij)     in the group algebra of S_N.

Diagonal entries play no role in `L_Q`. In every unitary representation `L_Q` is self-adjoint and `>= 0`. The deck at time `t` has law `exp(-t L_P)`; it is a random walk on `S_N`, so the start does not matter. For a partition `λ` of `N` let `d_λ` be the dimension of the irreducible representation `S^λ`, `Tr_λ` the trace on it, and `γ_λ(Q)` the smallest eigenvalue of `L_Q` on it. By Plancherel the chi-squared distance from uniform at time `T` is

    χ²(T) = sum_{λ != (N)} d_λ Tr_λ exp(-2T L_P),                          (0)

and the total variation distance is at most `sqrt(χ²(T))/2`.

`P_t` is symmetric and stochastic with eigenvalues `exp(-t λ_m) > 0`, so `|P_t(i,j)| <= max_i P_t(i,i)`. For `u > 0` let `M_u` be a finite constant with `N max_i P_{u t_rel}(i,i) <= M_u` for all large `N`. Then `trace P_{u t_rel} <= M_u`.

## 1. Comparison (Hermon, Kozma, Salez)

**Lemma 1.** `L_{P_t} <= t L_P` for all `t >= 0`, in every unitary representation.

*Proof.* The octopus inequality says: for `c_j >= 0` and `C = sum c_j`, `C sum_j c_j (1 - τ_0j) >= sum_{j<k} c_j c_k (1 - τ_jk)`. Let `Q` be symmetric and stochastic. Use it at each place `i` with `c_j = Q(i,j)`, `j != i`, `C = 1 - Q(i,i)`, and add up. The right side is `sum_{j<k} (1 - τ_jk) sum_{i != j,k} Q(i,j) Q(i,k)`, which is `L_{Q²}` without the terms `i = j` and `i = k`. Those are `sum_i Q(i,i) sum_{j != i} Q(i,j)(1 - τ_ij)`. Together: `2 L_Q >= L_{Q²}`. Apply this `n` times to `Q = (1 - t/2^n) + (t/2^n) P`, for which `L_Q = (t/2^n) L_P` and `Q^(2^n) -> P_t`. ∎

If `A >= B` are self-adjoint, the ordered eigenvalues of `A` are at least those of `B`. So for all `λ`, `T` and `t > 0`

    Tr_λ exp(-2T L_P) <= Tr_λ exp(-(2T/t) L_{P_t}),     γ_λ(P) >= γ_λ(P_t)/t.     (1)

## 2. Low layers

Let `k >= 1`, and let `Q` be symmetric and stochastic with eigenvalues `1 - β_m`, where `β_1 = 0` belongs to the constants. Let `p = max_{i != j} Q(i,j)`.

**Lemma 2.** For `s >= 0`,

    sum_{λ_1 = N-k} d_λ Tr_λ exp(-2s L_Q)  <=  (exp(2skp) S)^k / k!,     S = N sum_{m>=2} exp(-2s β_m).

*Proof.* Let `V_k` be the space of functions of `k` different places `x_1,...,x_k`, and `H_k` the subspace of those `f` for which the sum over each single `x_j`, the others being fixed, is zero.

*(a) Counting.* `V_k` is the permutation module of `(N-k, 1^k)`. It contains `S^λ` with `λ_1 = N-k` exactly `f_λ` times, where `f_λ` is the number of standard tableaux of `λ` without its first row. The orthogonal complement of `H_k` is spanned by functions that do not depend on one of the places, that is, by images of `V_{k-1}`; these contain only shapes with first row at least `N-k+1`. So all copies of `S^λ` with `λ_1 = N-k` lie in `H_k`. Also `d_λ <= binom(N,k) f_λ`. Hence the left side is at most `binom(N,k) Tr_{H_k} exp(-2s L_Q)`.

*(b) Energy.* For `f` in `H_k` let `Jf` be its extension by zero to all `k`-tuples. The sum of `Jf` over each single coordinate is zero, so `J` is an isometry from `H_k` into the `k`-th tensor power of the space `1^⊥` of functions with mean zero. On this tensor power let `D` be the sum over the coordinates of `1 - Q`; its eigenvalues are the sums `β_{m_1} + ... + β_{m_k}` with all `m_j >= 2`. Compare `<f, L_Q f>` with `<Jf, D Jf>`. Jumps of one card to a place without a card of the tuple contribute the same to both. In `D` a jump to an occupied place costs `Q(x_i,x_j) f(x)²`, twice for each pair. In `L_Q` the pair is exchanged instead, which costs at least 0 in total. So

    <f, L_Q f>  >=  <Jf, D Jf> - 2 sum_x sum_{i<j} Q(x_i,x_j) f(x)²  >=  <Jf, D Jf> - k² p |f|².

*(c) Trace.* The eigenvalues of the compression `J* D J` are at least the lowest eigenvalues of `D`. So `Tr_{H_k} exp(-2s L_Q) <= exp(2s k² p) (sum_{m>=2} exp(-2s β_m))^k`. Use `binom(N,k) <= N^k/k!`. ∎

Fix `0 < δ < 1` and `T = (1+δ)/2 · t_rel log N`. Fix `u` with `u <= δ/(1+δ)` and `u <= 1/8`. Take `Q = P_{u t_rel}` and `s = T/(u t_rel) = (1+δ) log N/(2u)`. Then `p <= M_u/N`. Put `κ = u δ / (4 (1+δ) M_u)`. For `k <= κN`

    2skp <= (1+δ) log N · k M_u/(u N) <= (δ/4) log N.

*The size of `S`.* Here `β_m = 1 - y_m` with `y_m = exp(-u t_rel λ_m)` and `sum y_m <= M_u`. At most `2 M_u` indices have `y_m >= 1/2`. For these `2s β_m >= 2s β_2 = (1+δ) log N (1 - e^{-u})/u >= (1+δ)(1 - u/2) log N >= (1 + δ/2) log N`. For all others `2s β_m >= s >= 4 log N`. So `S <= 2 M_u N^{-δ/2} + N^{-2}`.

By (1) and Lemma 2 the part of (0) with `1 <= N - λ_1 <= κN` is at most

    sum_{k>=1} (N^{δ/4} S)^k / k!  <=  exp((2 M_u + 1) N^{-δ/4}) - 1  ->  0.          (2)

## 3. The energy bound for high layers

**Lemma 3.** Let `Q` be symmetric and stochastic with nonnegative entries and nonnegative eigenvalues. Let `λ` be a partition of `N`, `R >= 0` an integer, `q = λ_{R+1}` and `m = λ_{R+1} + λ_{R+2} + ...`. Then

    γ_λ(Q) >= m/2 - (1/2 + q) trace(Q).

*Proof.* If `q = 0` then `m = 0` and there is nothing to prove.

*The space.* Take `R` bosonic colours `a` and `q` fermionic colours `c`, and for each place `i` creation operators `b*_{ia}` and `f*_{ic}`. All `b` commute, all `f` anticommute (also at different places), and `b` commutes with `f`. Let `F` be the space of states with exactly one particle at each place. `S_N` acts on `F` by permuting the places in the creation operators. The part of `F` in which colour `a` occurs `λ_a` times, and colour `c` as often as the `c`-th column of the diagram below row `R` is long, is the representation induced from the product of the trivial representations of the `S_{λ_a}` and the sign representations of the column groups. It contains `S^λ`: inducing the trivial representation gives `S^{(λ_1,...,λ_R)}`, inducing the signs gives `S^{λ'}` for the diagram `λ'` below row `R`, and `S^λ` occurs in the representation induced from `S^{(λ_1,...,λ_R)} ⊗ S^{λ'}` because `λ` without its first `R` rows is `λ'`. On this part the number of places with a bosonic colour is `N - m`.

*The transposition.* Let `E_AB^{(i)}` be (creation of colour `A` at `i`) times (annihilation of colour `B` at `i`), and `|B| = 1` for fermionic `B`, else 0. On `F`, for `i != j`,

    τ_ij = sum_{A,B} (-1)^{|B|} E_AB^{(i)} E_BA^{(j)}.

One checks this on the states `z*_{iA} z*_{jB} |0>`: for two bosons it is clear; for a fermion `c` at `i` and a boson `a` at `j` the term is `- b*_{ia} f_{ic} f*_{jc} b_{ja}`, which gives `f*_{jc} b*_{ia} |0>`; for fermions `c != d` the term `- f*_{id} f_{ic} f*_{jc} f_{jd}` gives `f*_{jc} f*_{id} |0>`; for `c = d` one gets `-1`. In each case this is the state with `i` and `j` exchanged. Other particles are not touched, since each product is even.

Let `B_i` and `F_i = 1 - B_i` be the projections to a bosonic and to a fermionic colour at `i`. We bound `sum_{i != j} Q(i,j) τ_ij` from above in three parts.

*Two bosons.* `B_i B_j` commutes with `τ_ij`, so `B_i B_j τ_ij <= B_i B_j`. The entries of `Q` are nonnegative with row sums 1, so this part is at most `sum_{i,j} Q(i,j) B_i B_j <= sum_i B_i = N - m`.

*Two fermions.* This part is `- sum_{c,d} sum_{i != j} Q(i,j) (E_dc^{(i)})* E_dc^{(j)}`. With the terms `i = j` included, the inner sum is `>= 0`, because `Q` has nonnegative eigenvalues. The terms `i = j` are `Q(i,i) E_cd^{(i)} E_dc^{(i)} = Q(i,i) E_cc^{(i)}`. So this part is at most `q sum_i Q(i,i) F_i`.

*A boson and a fermion.* The terms with `A = a`, `B = c` are `- sum_{i != j} Q(i,j) (E_ca^{(i)})* E_ca^{(j)}`, and as before at most `sum_i Q(i,i) E_aa^{(i)}` for each `a` and `c`. The terms with `A = c`, `B = a` are the same, since `E_ca^{(i)}` and `E_ac^{(j)}` are odd and anticommute for `i != j`. Together at most `2q sum_i Q(i,i) B_i`.

So `sum_{i != j} Q(i,j) τ_ij <= N - m + 2q trace(Q)`, and

    L_Q = (1/2) sum_{i != j} Q(i,j)(1 - τ_ij) >= (1/2)(N - trace(Q)) - (1/2)(N - m) - q trace(Q). ∎

**Lemma 4.** With `R` and `m` as in Lemma 3, `d_λ² <= (R+1)^{2N} N^m`.

*Proof.* `S^λ` occurs in the representation induced from (trivial of `S_{λ_1} x ... x S_{λ_R}`) ⊗ `S^{λ'}`. Its dimension is a multinomial coefficient with `R+1` parts, at most `(R+1)^N`, times `d_{λ'} <= sqrt(m!)`. ∎

## 4. High layers

It remains to bound the part of (0) with `N - λ_1 > κN`. It is at most the sum of `d_λ² exp(-2T γ_λ(P))`. There are at most `exp(C sqrt N)` partitions. So it is enough to find a constant `κ' > 0` with `d_λ² exp(-2T γ_λ(P)) <= exp(CN - κ' N log N)` for all these `λ`.

*A crude comparison.* Let `w = log(2 M_1)`, enlarging `M_1` so that `M_1 >= 1`, and `θ = 1 + w`. By the spectral theorem and Cauchy–Schwarz `|N P_{θ t_rel}(i,j) - 1| <= e^{-w} M_1 = 1/2`. So all entries of `P_{θ t_rel}` are at least `1/(2N)`. Let `K` be the matrix with all entries `1/N`. By (1), `γ_λ(P) >= γ_λ(K)/(2θ t_rel)`. The sum of all transpositions acts on `S^λ` as the sum of the contents, at most `sum_a λ_a(λ_a - 1)/2 <= N(λ_1 - 1)/2`. So `γ_λ(K) >= (N - λ_1)/2`.

Put `κ' = κ/(8θ)`, `M = M_{1/8}`, `ε = κ'/(8M)`. For a given `λ` let `R` be the number of rows of length at least `εN`. So `R <= 1/ε` and `q < εN`. Let `m` be the number of boxes below row `R`. By Lemma 4 `d_λ² <= exp(CN) N^m` with `C` depending on `ε` only.

*Case `m >= κ'N`.* Use (1) with `t = t_rel/8` and Lemma 3 for `P_{t_rel/8}`, whose trace is at most `M`:

    γ_λ(P) >= (8/t_rel) (m/2 - (1/2 + εN) M) >= (8/t_rel) (m/2 - m/8 - M/2) >= (8/t_rel)(m/4)

for large `N`. So `2T γ_λ(P) >= 2 m log N`, and the term is at most `exp(CN) N^{-m} <= exp(CN - κ' N log N)`.

*Case `m < κ'N`.* The crude comparison gives `2T γ_λ(P) >= log N · κN/(4θ) = 2 κ' N log N`, and `d_λ² <= exp(CN + κ' N log N)`. The term is again at most `exp(CN - κ' N log N)`.

With (2) this proves `χ²(T) -> 0`, the first half of Theorem 1.

## 5. Lower bounds

Let `h(x,y) = N P_t(x,y) - 1` and, for a deck `σ` with card `x` at place `σ(x)`, `F(σ) = sum_x h(x, σ(x))`. Start with each card `x` at place `x`.

*Means.* All row and column sums of `h` are 0, so `F` has mean 0 under the uniform law. At time `t` its mean is `sum_{x,y} P_t(x,y) h(x,y) = N trace(P_{2t}) - N = S(t) =: S`.

*Variance under the uniform law.* `sum_{x,y} h²/(N-1) = N S/(N-1) <= 2S`.

**Lemma 5.** For any functions `g_x` on the places, the variance of `sum_x g_x(σ_t(x))` is at most twice the sum over `x` of the variances of `g_x(X_t)`, where `X` is the walk of one card from `x`.

*Proof.* Let `φ_x = P_{t-r} g_x`. The conditional mean of the statistic given the deck at time `r` is `sum_x φ_x(σ_r(x))`, a martingale in `r`. When `i` and `j`, with cards `x` and `y`, are exchanged, it changes by `(φ_x(j) - φ_x(i)) + (φ_y(i) - φ_y(j))`, whose square is at most twice the sum of the two squares. Integrate against the rates. The variance of `g_x(X_t)` is in the same way the mean of the integral over `r` of `sum_j P(X_r,j) (φ_x(j) - φ_x(X_r))²`. ∎

So at time `t` the variance of `F` is at most `2 sum_{x,y} P_t(x,y) h(x,y)² <= 2 (1 + h_max) S`, because `P_t = (1+h)/N` and `sum h² = N S`. Compare the event `F > S/2` under both laws with Chebyshev's inequality. The total variation distance is at least

    1 - (8 (1 + h_max) + 8)/S.

*Theorem 2.* If `P_t(x,x)` does not depend on `x`, then `h_max = P_t(x,x) N - 1 = S(t/2)/N`. By Cauchy–Schwarz `S(t/2)² <= S(t) S(0) <= N² S(t)`, so `h_max <= sqrt(S)`. This gives `1 - 8/sqrt(S) - 16/S`.

*Theorem 1.* Under (R) and for `t = (1-δ)/2 · t_rel log N >= t_rel` we have `h_max <= M_1`, and `S(t) >= N exp(-2 λ_2 t) = N^δ -> infinity`. ∎

## 6. Condition (R) for tori and grids

Simple random walk in continuous time on a product of `d` equal factors moves in each factor independently, at rate `1/d`. So `N P_{u t_rel}(x,x)` is the product of the same quantity for the `d` factors at time `u` times the relaxation time of one factor. For the path with `n` places (staying put at an end instead of leaving) the eigenvalues are `1 - cos(πj/n)`, `0 <= j < n`, with eigenfunctions bounded by `sqrt(2/n)`, and `(1 - cos(πj/n))/(1 - cos(π/n)) >= 4j²/π²`. So the quantity is at most `1 + 2 sum_{j>=1} exp(-4uj²/π²)`, for all `n`. For the cycle the same holds with `j` up to `n/2`, each eigenvalue twice. For transitive graphs see Hermon, Kozma and Salez, Corollary 2.
