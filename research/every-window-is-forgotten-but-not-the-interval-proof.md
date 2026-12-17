---
rg: 2
id: every-window-is-forgotten-but-not-the-interval-proof
kind: route
title: "Cards in single file keep their order, but a window does not know which part it sees; small random codes hide more and more"
target: every-window-is-forgotten-but-not-the-interval
requires: []
---

Setting as in `every-window-is-forgotten-but-not-the-interval`.

## 1. The rule of Theorem 1

A letter is a pair `(c_i, u_i)` with `c_i` in `{0, +, -}` (empty, red card, blue card) and a coin `u_i` in `{0,1}`. The *active* bonds are the `(i,i+1)` with `u_i = 1` and `u_(i+1) = 0`. Two active bonds never share a place. For a bond `b = (i,i+1)` let `τ_b` exchange `c_i` and `c_(i+1)` if exactly one of them is 0, and do nothing otherwise. Let `σ_u` be the product of the `τ_b` over the active bonds. One step replaces `(c,u)` by `(σ_u c, u')` with fresh fair coins `u'`.

The new letter at `i` depends on the places `i-1, i, i+1`, and given the state before the new letters are independent. Let `π` be the law of independent uniform `c_i` and `λ` the law of fair coins. Every `τ_b` permutes the nine pairs of values on `b`, so it preserves `π`. So `σ_u` preserves `π`, and `nu = π x λ` is stationary. Moreover `σ_u σ_u = 1`.

## 2. The information stays

Number the cards at time 0 from left to right so that number 1 is the first one at a place `>= 0`. The rule keeps their order. Let `K` be the number of the first card in `[0,n)` at time `t`; if there is no card there, put `K = 1`. A card moves at most one place in each step. Card `K` was at a place `>= -t` at time 0, so `K >= 1-t`. If `K > 1`, the cards `1, ..., K-1` are now at negative places, so they were in `[0,t)` and `K-1 <= t`. So `K` takes at most `2t+1` values, the numbers from `1-t` to `t+1`.

Let `Z` be the pattern of empty places and cards in `[0,n)` at time `t` together with the coins there, and `C` the word of the colours there. The start, `Z` and `K` determine `C`. So the entropy of the state on `[0,n)` at time `t`, given the start, is at most `H(Z) + log(2t+1)`. Without the start it is `H(Z) + (2/3)n log 2`. The difference is the information. This is point 2.

*Point 3.* Let two laws on words of length `n` with 6 letters have a coupling in which the mean share of different letters is `α <= 5/6`. By Fano's inequality at every place and concavity, their entropies differ by at most `n φ(α)` with `φ(α) = -α log α - (1-α) log(1-α) + α log 5`. Take the mean over the start; `φ` is concave. So

`(2/3) n log 2 - log(2t+1) <= n φ(α_t(n))`.

For `n >= 6 log(2t+1)/log 2` this gives `φ(α_t(n)) >= (1/2) log 2 = 0.3465...`. Since `φ` increases on `[0,5/6]` and `φ(0.065) < 0.3455`, we get `α_t(n) >= 0.065`. []

## 3. Every window is forgotten

For `h` in `L²(π)` let `Qh(c)` be the mean of `h(σ_u c)` over the coins `u`. For `f` in `L²(nu)` let `f'(c)` be the mean of `f(c,u)` over `u`. Then `P_t f(c,u) = (Q^(t-1) f')(σ_u c)` for `t >= 1`. So `||P_t f|| = ||Q^(t-1) f'||`, and it is enough to show that `Q^t h` tends to 0 for every `h` with mean 0.

`Q` is a mean of the operators `h -> h∘σ_u`. These are unitary and their own inverses. So `Q` is self-adjoint with norm at most 1. By the spectral theorem it is enough that `QG = εG` with `ε = 1` or `ε = -1` holds only for constants `G`, and only for `G = 0` if `ε = -1`.

*Step 1: `G∘τ_b = G` for every bond `b`.* Let `||G|| = 1`. Then `1 = <εG, QG>` is the mean of `<εG, G∘σ_u>`, and these numbers have real part at most 1. So `G∘σ_u = εG` for almost all `u`. Let `b = (i,i+1)`. Take `u` with `u_(i-1) = 0`, `u_i = 1`, `u_(i+1) = 0`, and let `v` be `u` with `v_i = 0`. Then `v` has the same active bonds as `u` except `b`, so `σ_u = τ_b σ_v`. For almost all such `u` the equation holds for `u` and for `v`. So `(G∘τ_b)∘σ_v = εG = G∘σ_v`, and `G∘τ_b = G`.

*Step 2: `G` does not depend on the colours.* Let `η` be the pattern of empty places and cards. Fix `L` and let `G_L` be the conditional mean of `G`, given `c` on `W = [-L,L)`. For `N >= 1` let `Φ_N` be the following map. It exchanges the patterns `η` on `[-L-N,-L)` and `[L,L+N)` by translation, leaves `η` as it is elsewhere, and leaves the order of the colours as it is. In the box `[-L-N, L+N)` the number of cards stays the same. So for each of the finitely many patterns in the box, `Φ_N` is a product of finitely many `τ_b`. So `G∘Φ_N = G`. And `Φ_N` preserves `π`: the new pattern has the same law, and given the pattern the colours are independent and uniform.

Let `D` be the number of cards in `[L,L+N)` minus the number in `[-L-N,-L)`, before the map. The pattern on `W` stays, and the `j`-th card in `W` gets the colour of the card that is `D` numbers further to the right. There are at most `2L` cards in `W`. So if `|D| >= 2L`, then, given `η`, the colours in `W` before and after the map belong to different cards and are independent. The probability of `|D| < 2L` tends to 0 for `N -> infinity`, since `D` is a sum of `N` independent symmetric variables with values in `{-1,0,1}` that are not constant. `G_L` is bounded. So the mean of `G_L` times the complex conjugate of `G_L∘Φ_N` tends to `||g_L||²`, where `g_L` is the conditional mean of `G_L`, given `η`. The same mean with `G` for `G_L` is `||G||²`. The two differ by at most `2||G|| ||G-G_L||`. So

`||G||² <= ||g_L||² + 2||G|| ||G-G_L||`.

Let `L -> infinity`. Then `G_L -> G`, and `g_L` tends to the conditional mean of `G`, given `η`. So this conditional mean has at least the norm of `G`, and `G` is a function of `η`.

*Step 3.* `τ_b` exchanges `η_i` and `η_(i+1)`. So `G` is a function of the independent, equally distributed `η_i` that does not change under finite permutations. By the theorem of Hewitt and Savage it is constant. For `ε = -1` the equation `G∘σ_u = -G` then gives `G = 0`. This is point 1. ∎

## 4. Theorem 2

A letter is a pair `(x_i, s_i)` of bits. `x` carries the information, `s` is a lane for random bits. All sums are modulo 2.

*Codes.* Let `m = 2^k`, `0 < e < 1`, and let `w` be a whole number with `m H(w/m) < d`, `d = ceil(em)`, `w <= m/2`, where `H` is the binary entropy with logarithms to base 2. There are at most `2^(m H(w/m))` words of length `m` with at most `w` ones. For a random `d x m` matrix `A` of bits each word `v ≠ 0` has `Av = 0` with probability `2^(-d)`. So there is a matrix `A_k` with `A_k v ≠ 0` for all `v ≠ 0` with at most `w` ones. One can take `w = w_k = floor(c e m/log(2/e))` with an absolute constant `c > 0`.

Take `e = ε_k = β' k^(-1-ε/2)` and the rounds `k = k_0, k_0+1, ...`, with `β'` so small and `k_0` so large that the sum of the `ε_k + 2^(-k)` is at most `β`, and that all `w_k >= 2`.

*Round `k`.* The line is cut into blocks of length `m = 2^k`. The round lasts `m + d + 1` steps, `d = ceil(ε_k m)`. In every step the lane moves one place to the right inside each block, and the first place of each block gets a fresh bit. Let `ξ_j`, `1 <= j <= d`, be the fresh bit of step `j` of the round. It stands at the `i`-th place of the block after step `j+i-1`. In step `j+i` the rule adds `A_k(j,i) ξ_j` to `x` at this place. Other bits of the lane are not used. In the last step all places of the lane get fresh bits. So the round adds to `x` on each block the word `sum_j ξ_j A_k(j, .)`. The rule needs the place and the time to know `i`, `j` and `A_k`; its range is 1. Given the state before, the new letters are independent. Every step keeps the independent uniform letters: `x` changes by a function of `s`, and `s` is moved and filled up with fresh bits.

*Point 1.* Let round `k` be finished, let `J` be a window of length `ℓ <= w_k`, and let `v ≠ 0` be a word that is 0 outside `J`. On some block `B` of round `k` the part `v_B` is not 0, and it has at most `w_k` ones. So `A_k v_B ≠ 0`, and the round has added to the sum of `v_i x_i` the fresh bit `ξ·A_k v_B`, among others that are independent of it. So this sum is a fair bit, from every start and given everything before the round. Since this holds for all `v`, `x` is uniform on `J`. Later rounds add words that do not depend on `x`, so it stays uniform on `J`, also given the later random bits. The lane in a later round consists of fresh bits that are independent of `x` at the end of round `k`. So `(x,s)` is uniform on `J` at all times after round `k`.

The rounds up to `k` take at most `sum_(j<=k) (2·2^j + 2) <= 6·2^k` steps. For `ℓ > w_(k_0)` let `k` be the first number with `ℓ <= w_k`. Then `ℓ > w_(k-1)`, and `2^k/w_(k-1) <= C' k^(1+ε/2) log k <= C'' k^(1+ε)`, while `k <= C''' log ℓ`. So round `k` is over after at most `C ℓ (log ℓ)^(1+ε)` steps. For the finitely many smaller `ℓ` take `C` large.

*Point 2.* Up to the time `t` finitely many rounds have begun. In round `k` at most `2^(-k) n + 2` blocks meet `[0,n)`, and each uses at most `ε_k 2^k + 1` random bits. So, given the start, `x` on `[0,n)` at time `t` is a function of at most `n sum_k (ε_k + 2^(-k)) + C_t <= βn + C_t` bits. The mean of the entropy without the start is taken for a start with independent uniform letters, and there `x` is uniform and has `n` bits. The difference is at least `(1-β)n - C_t` bits. ∎

## 5. Reversible rules

Let `P` be self-adjoint in `L²(nu)`; its norm is at most 1. Let `A` be an event on a finite interval and `f = 1_A - nu(A)`. The spectral measure `m` of `f` lives on `[-1,1]`, and

`nu(A and A_(2s)) - nu(A)² = <f, P^(2s) f> = ∫ z^(2s) dm(z)`.

If `m` gave a positive mass to `|z| >= ρ` for some `ρ > exp(-g)`, this would be at least a constant times `ρ^(2s)`, against the assumption. So `f` lies in the spectral subspace for `|z| <= exp(-g)`. This subspace is closed, and the functions `f` span a dense subspace of all functions with mean 0. So `||P_t h|| <= exp(-gt) ||h||` for all `h` with mean 0. For events `A, B` the covariance of `B` and `A_t` is `<1_B - nu(B), P_t(1_A - nu(A))>`, at most `exp(-gt)/4`.

So the condition of `a-line-has-at-most-one-fast-phase` holds with `C = 1` and `b = 0`. Its coupling (Lemma B of `a-rate-for-rivals-of-a-fast-phase-proof`) does not use positive probabilities. It couples the process from a start with the law `nu` and an independent process with the law `nu`, so that for every `e > 0` there is a time `T` at which the mean share of different letters on all long intervals is at most `e`. At all later times this holds too: couple the states `T` steps before. So long intervals are forgotten. []

## 6. Linear rules

Let `R` be the ring of Laurent polynomials in `D` variables over `F`. A finite set of coordinates with coefficients is a vector `v` in `R^k`, and `v·x` is its value on the state `x`. With the transposed matrices `M*` and `N*`

`v·x_T = (M*^T v)·x_0 + sum over j < T of (N* M*^j v)·ξ_(T-1-j)`.

Let `V_T` be the set of all `v` with `N* M*^j v = 0` for all `j < T`. For `v` in `V_T` the number `v·x_T` is determined by the start. For every other `v` it is uniform in `F`, from every start.

*The sets `V_T` stop to change at the latest at `T = k`.* `V_T` is the kernel of a linear map from `R^k` to a free module. So `R^k/V_T` has no torsion. If `V_(T+1)`, a part of `V_T`, has the same rank, then `V_T/V_(T+1)` is a torsion module inside `R^k/V_(T+1)`, so it is 0. So the rank falls as long as the sets change, and it starts at `k`. And `V_(T+1)` consists of the `v` with `N*v = 0` and `M*v` in `V_T`. So once `V_(T+1) = V_T`, nothing changes any more. In the same way the kernels of `M*^T` stop to change at the latest at `T = k`.

*Elements of `V_k` vanish.* Let `v` be in `V_k`. Then `v·x_T = (M*^T v)·x_0` for all `T`. By assumption the limit of its law is the same for every start, and for the start 0 the value is 0. So for every `x_0` we have `(M*^T v)·x_0 = 0` from some time on. Let `S_m` be the closed group of all `x_0` with `(M*^T v)·x_0 = 0` for all `T >= m`. These groups increase, and their union is the compact group of all states. By Baire's theorem one of them is open, so it has finite index. So the increasing groups are at last constant, and one of them is everything. So `M*^T v = 0` for some `T`, and then `M*^k v = 0`.

So at time `k`, for every start, `v·x_k = 0` for `v` in `V_k`, and `v·x_k` is uniform for all other `v`. The laws of all windows at time `k` are determined by this, because the means of all characters are. So the law of `x_k` is the same for every start. ∎

## 7. The lemma on clocks

*Let `P` be the matrix of a Markov chain with `M >= 2` states. Let 1 be a simple eigenvalue and let all others have modulus at most `exp(-g)`, `g > 0`. Let `n` be a function of the state with values in `0, 1, 2, ...`. Suppose that with probability 1 it falls by 1 in a step if it is positive, and takes a value `>= K` after a step from a state with `n = 0`, where `K >= 1`. Then `K <= log(M)/g`.*

*Proof.* Let `1 <= m <= K`. We show that no state `x` can return to itself after exactly `m` steps. Let `n = n(x)`. If `m <= n`, the clock shows `n-m` after `m` steps, and this is not `n`. If `m > n`, the clock shows a number `k >= K` after `n+1` steps. Up to step `m` it runs for `m-n-1 < K` further steps, so it is not set again before, and at step `m` it shows `k-(m-n-1)`. If this were `n`, then `k = m-1 < K`. So all diagonal elements of `P^m` are 0. But the trace of `P^m` is 1 plus the sum of the `m`-th powers of the `M-1` other eigenvalues. So `1 <= (M-1) exp(-gm)`. Take `m = K`. ∎

## 8. Positive probabilities and independent letters

Every letter has probability at least `p > 0` at every step, and `nu` is the product of laws `q_i`. The rule may depend on place and time, if every step keeps `nu`. `D_J(μ)` is the relative entropy of `μ` with respect to `nu` on the finite set `J` of places, and `J^+` is `J` with all places within distance `r`. The mean of the chance of a letter `b` at `i` under `nu` is `q_i(b)`, so `q_i(b) >= p`.

The lemma is, up to the constants, the entropy bound of I. Marcovici and S. Taati ([arXiv:2605.16904](https://arxiv.org/abs/2605.16904), Proposition 4.6). We give a proof, so that the page can be read alone.

**Lemma.** *If `μ'` is the law one step after `μ`, then `D_J(μ') <= (1-p) D_(J^+)(μ)`.*

*Proof.* Let `φ_i(x,b)` be the chance of the new letter `b` at `i`. As `φ_i >= p >= p q_i`, we have `φ_i = p q_i + (1-p) φ'_i` with another rule `φ'`.

*`φ'` keeps `nu`.* For letters `b_i` at the places of `J`, multiply out:

    (1-p)^{|J|} E_nu prod_{i in J} φ'_i(x,b_i)  =  sum over S in J of  prod_{i not in S} (-p q_i(b_i)) · E_nu prod_{i in S} φ_i(x,b_i)
                                              =  prod_{i in J} q_i(b_i) · sum over S of (-p)^{|J|-|S|}  =  (1-p)^{|J|} prod_{i in J} q_i(b_i).

*One step.* Put each place of `J` into a random set `S` with chance `1-p`, independently. On `S` use `φ'`, elsewhere take fresh letters with the laws `q_i`. This is the rule `φ`. Let `μ*` be the law one step after `μ` under `φ'`. Relative entropy is convex, and the fresh letters cost nothing. So `D_J(μ') <= E D_S(μ*)`. Number the places of `J`, and let `g_i` be the mean relative entropy of the letter at `i` under `μ*`, given the letters at the places of `J` before `i`, with respect to `q_i`. By the chain rule `D_J(μ*)` is the sum of all `g_i`. If fewer letters are given, the relative entropy with respect to the fixed law `q_i` does not grow, by convexity. So `D_S(μ*)` is at most the sum of `g_i` over `S`, and `E D_S(μ*) <= (1-p) D_J(μ*)`. Since `φ'` takes `nu` to `nu`, data processing gives `D_J(μ*) <= D_(J^+)(μ)`. ∎

*The case in the claim.* For one fixed start `x` we have `D_J = sum_{i in J} log(1/q_i(x_i)) <= |J| log(1/p)`. After `t` steps, on `J = [0,n)`,

    D  :=  D_J(P_t(x, .))  <=  (1-p)^t (n+2rt) log(1/p).

*Marton's inequality.* Choose the letters of both words one after the other. Given the letters so far, the next letter of the first word has its conditional law, the next letter of the second one the law `q_i`. Couple the two so that they differ with the smallest chance. By Pinsker's inequality this chance is at most `(D_i/2)^{1/2}`, with `D_i` the relative entropy of the first law with respect to the second. The mean of the sum of the `D_i` is `D`. So by the Cauchy-Schwarz inequality the mean number of different letters is at most `(nD/2)^{1/2}`. Divide by `n`. ∎
