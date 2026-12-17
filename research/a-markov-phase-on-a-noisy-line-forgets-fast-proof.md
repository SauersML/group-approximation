---
rg: 2
id: a-markov-phase-on-a-noisy-line-forgets-fast-proof
kind: route
title: "Noise erases random blocks, and a Markov chain loses a fixed share of relative entropy when random blocks are erased"
target: a-markov-phase-on-a-noisy-line-forgets-fast
requires: []
---

Setting and notation as in `a-markov-phase-on-a-noisy-line-forgets-fast`. For a law `λ` on a finite set `W` of places and `R` in `W` put

`D^R(λ) = D_W(λ|nu) - D_(W without R)(λ|nu)`.

This is the mean relative entropy of the letters on `R`, given the letters on the rest of `W`. It is at least 0 and grows with `R`, since `D_S(λ|nu)` grows with `S`.

**Blocks.** Let `M = max(m, 2r+1)`. Cut the line into blocks `B_i = [c_(i-1), c_i)` of length `M`.

## 1. One step erases random blocks

**Lemma 1.** *There is `θ > 0`, depending only on `r, p, |𝒜|, M`, with the following property. Let `J` be an interval, and let `W` be a union of consecutive blocks that contains all places within distance `r` of `J`. Let `R` be the union of random blocks of `W`, each taken with probability `θ`, independently. If `λ'` is the law one step after `λ`, then `D_J(λ'|nu) <= D_W(λ|nu) - E D^R(λ)`.*

*Proof.* Let `δ = min(|𝒜|p, 1/2)`. The new letter at each place `j` can be drawn so: with probability `δ` it is a uniform letter ("fresh"), otherwise it is drawn from another law that depends on the letters before at distance at most `r`. Which places are fresh is decided independently of each other and of the state before.

Let `g_i` be the event that all `2r` places in `[c_i - r, c_i + r)` are fresh, and `f_i` the event that all `M-2r >= 1` places in `[c_(i-1)+r, c_i-r)` are fresh. All these events are independent. Call the block `B_i` *erased* if `g_(i-1), f_i, g_i` all occur. Then all letters that could depend on `B_i` are fresh. Let `R_0` be the union of the erased blocks of `W`.

*Comparison with independent blocks.* We claim: given which of the other blocks are erased, `B_i` is erased with probability at least `θ = δ^(3M-2r)`. Fix all the events except `f_(i-1), g_(i-1), f_i, g_i, f_(i+1)`. Suppose that some choice of these five gives a certain pattern of the other blocks. Then the following choice gives the same pattern, and `B_i` is erased: `g_(i-1), f_i, g_i` occur; `f_(i-1)` occurs exactly if `B_(i-1)` is erased in the pattern; the same for `f_(i+1)` and `B_(i+1)`. Indeed, if `B_(i-1)` is erased in the pattern, then `g_(i-2)` occurs. This choice has probability at least `δ^(4r) δ^(3(M-2r))`, since the chance that `f_i` does not occur is at least `1/2 >= δ >= δ^(M-2r)`. This proves the claim. So `R_0` and `R` can be coupled with `R` contained in `R_0`.

*Entropy.* Fix which places are fresh. Then the new letters on `J` arise from the letters on `W` without `R_0` by a fixed kernel, the same for `λ` and for `nu`. Relative entropy is jointly convex in its two arguments, and `nu` is kept by the step. So by data processing

`D_J(λ'|nu) <= E D_(W without R_0)(λ|nu) = D_W(λ|nu) - E D^(R_0)(λ) <= D_W(λ|nu) - E D^R(λ)`. ∎

## 2. The inequality (E)

**(E)** *There is `K >= 1` such that for every finite union `W` of consecutive blocks and every law `λ` on `W`: `θ D_W(λ|nu) <= K E D^R(λ)`, with `R` as in Lemma 1.*

**Lemma 2.** *A Markov measure `nu` of order `m` as in the setting satisfies (E), with `K` depending only on `r, p, |𝒜|, m`.*

*Proof.* Let `y_i` be the word on the block `B_i`. As `M >= m`, the words `y_1, ..., y_k` on `W` form a Markov chain under `nu`. So `nu` on `W` is a spin system on a path with `k` vertices, with one interaction for each edge and one field for each vertex.

*Bounded marginals.* Under `nu` the letters at one time are independent given the state at the time before, and each has probability at least `p`. So given any other letters of `W`, each letter has conditional probability at least `p` for each value, and each word on a block has conditional probability at least `β = p^M`.

*Spectral independence.* Fix some of the words ("a pinning"). The others still form a Markov chain, with transition probabilities at least `β`, by what was just said. So the influence of the word on `B_i` on the word on `B_j`, in total variation, is at most `(1-β)^|i-j|`. The rows of the influence matrix therefore have absolute sums of at most `4/β`, and so its largest eigenvalue is at most `4/β`.

Theorem 1.7 of Blanca, Caputo, Chen, Parisi, Štefankovič and Vigoda says: for a spin system on a graph of maximal degree `Δ` which is `η`-spectrally independent and has marginals bounded below by `β`, there is a constant `K(β, η, Δ)` such that for every probability distribution `α` on the sets `A` of vertices, and every `h >= 0`,

`min_v ( sum of α_A over the A that contain v ) · Ent h <= K · sum of α_A nu[Ent_A h]`.

Take for `α` the law of `R`; every vertex lies in `R` with probability `θ`. Take for `h` the density of `λ` with respect to `nu` on `W`. Then `Ent h = D_W(λ|nu)` and `nu[Ent_A h] = D^A(λ)`. This is (E). ∎

*The quoted theorem, word for word* (arXiv:2103.07459, version 1, page 5):

> **Theorem 1.7.** For an arbitrary spin system on a graph of maximum degree Δ, if the system is η-spectrally independent and b-marginally bounded, then general block factorization of entropy (1.5) holds with constant C = C(b, η, Δ). Moreover, all heat-bath block dynamics have optimal mixing and optimal entropy decay. The constant C satisfies C = (2/b)^(O(Δ(1+η/b))).

The inequality (1.5) there is `δ(α) Ent f <= C sum_B α_B μ[Ent_B f]`, for all probability distributions `α` on the subsets `B` of the vertices and all `f` with values `>= 0`, with `δ(α) = min_x sum_(B contains x) α_B`. Our `β` is `b` there.

*Its hypotheses, checked in the text of the paper.*

1. *A matrix of its own for each edge: covered.* Section 2.1 defines a spin system by "nonnegative symmetric matrices" `A_xy`, one for each edge, and vectors `B_x`, one for each vertex. Our matrices are not symmetric. This is repaired so: give the words on even and on odd blocks different names, forbid the wrong names at each vertex, and extend the matrix of each edge symmetrically, with entries 0 between two names of the same kind.
2. *Maximal degree at least 3: not assumed.* Theorem 1.7 and the two theorems from which it is derived (3.2 and 5.1) have no lower bound for `Δ`. The condition `Δ >= 3` occurs only in results on the Ising and Potts models. Here `Δ = 2`.
3. *Every number of vertices: covered by the statement, but by the proof there only for large numbers.* The proof of Theorem 5.1 ends with "for all sufficiently large n", where the size depends only on `β`, `η` and `Δ`. This is enough here: let `W` be contained in a longer union `W'` of blocks, and continue `λ` from `W` to `W'` with the conditional law of `nu`. Then `D_(W')` of the new law is `D_W(λ|nu)`, and its `D^R` is at most `D^(R ∩ W)(λ)`, since relative entropy on `W'` without `R` is at least that on `W` without `R`. So (E) for `W'` implies (E) for `W`.
4. *Zero entries, and marginals of allowed values only: covered, with zeros in the matrices.* The matrices may have zeros, as in the example of the hard-core model in Section 2.1. Whether the fields may have zeros is not said clearly: they are vectors in `R_+^q`, and the paper writes `R_+` mostly for the numbers `>= 0`, but once for positive weights. No zeros in the fields are needed: a boundary condition next to the first vertex, which the setting allows, fixes the kind of name there, and the zeros of the matrices then fix it at all other vertices. The degree stays 2. Definition 1.5 asks for the lower bound `b` only for values that are allowed under the pinning.

The paper also assumes throughout that all allowed states are connected by changes at single vertices, under every pinning. This holds here, since all words with the right names are allowed.

## 3. The theorem

By Lemma 1 and (E), `D_J(λ'|nu) <= (1-c) D_W(λ|nu)` with `c = θ/K`. For an interval `J` of length `n` one can take `W` of length at most `n + a` with `a = 2r + 2M`. After `t` steps

`D_J( P_t(x, .)|nu ) <= (1-c)^t max D_W(δ_x|nu)`,

with an interval `W` of length at most `n + at`. For one state `x` we have `D_W(δ_x|nu) = log(1/nu(x_W)) <= |W| q`, since `nu` gives every word on `W` probability at least `p^|W|`. This is the theorem.

*Part 1* is Pinsker's inequality. *Part 3*: a stationary measure is a mean of the laws `P_t(x, .)`, so by part 1 it equals `nu` on every window.

*Part 2.* Let `J` be the union of `k` consecutive blocks; for other intervals enlarge `J`, which costs only a constant factor, since `n >= 1`. Let `λ` be the law of `P_t(x, .)` on `J` and `D` its relative entropy with respect to `nu`. Choose the words `X_1, X_2, ...` of `λ` and `Y_1, Y_2, ...` of `nu` one after the other. Given all words before, `X_i` has its conditional law `λ_i` and `Y_i` the law `N_i(Y_(i-1), .)`, where `N_i` is the transition of `nu`, and `N_1` the law of its first word; couple them so that they differ with the smallest chance. This chance is at most the distance between `λ_i` and `N_i(X_(i-1), .)`, plus `1-β` if `X_(i-1) ≠ Y_(i-1)`. Let `D_i` be the relative entropy of `λ_i` with respect to `N_i(X_(i-1), .)`. By Pinsker's inequality

`Prob(X_i ≠ Y_i) <= E (D_i/2)^(1/2) + (1-β) Prob(X_(i-1) ≠ Y_(i-1))`.

Sum over `i`. Since the mean of the sum of the `D_i` is `D`, the mean number of different words is at most `β^(-1) (kD/2)^(1/2)`. Multiply by `M` and divide by `n`. ∎

## 4. Rules close by

J. Bérard ([arXiv:2106.07219](https://arxiv.org/abs/2106.07219)) calls a rule on a line with range 1, the same at all places and times, *exponentially ergodic* if there are `a', b' > 0` such that for all `t`, all starts and all finite sets `I` of places the law on `I` at time `t` differs from that of a fixed measure by at most `a' |I| exp(-b't)` in total variation. Corollary 1 there: if such a rule has positive rates, every rule close enough to it is exponentially ergodic, too.

*The condition holds here.* Let `ε(n,t) = ( (1-c)^t (n+at) q/2 )^(1/2)` be the bound of part 1 for intervals of length `n`. Let `I` be a finite set of places. Put two neighbouring places of `I` into the same group if their distance is at most `2rt+1`. For each start the letters at time `t` in different groups are independent, since they depend on disjoint parts of the start and of the noise. A group with `k` places lies in an interval of length at most `k(2rt+1)`. So for two starts the laws on `I` at time `t` differ by at most the sum over the groups of `2ε(k(2rt+1), t)`. This is at most `2|I| ε(2rt+1, t)`, since `ε(kn,t) <= k ε(n,t)`. The same bound holds for `nu` in place of one of the starts, since `nu` is a mean of laws at time `t`. And `ε(2rt+1, t)` falls exponentially fast with `t`.

*Range 1.* Cut the line into blocks of `r` places and take the words on the blocks as letters. This is a rule with range 1 and positive rates, the same at all places and times. A set of `|I|` blocks has `r|I|` places, so the condition holds for it with `ra'` in place of `a'`. Let the probabilities of another rule of range `r`, the same at all places and times, differ from the given ones by less than `d < p`. Then they are at least `1 - d/p` times the given ones, and for words on blocks at least `(1 - d/p)^r` times. This is the closeness that is used in the proof of Corollary 1. So for small `d` the other rule on blocks is exponentially ergodic, and then the other rule forgets every start exponentially fast. ∎

*A slip in the source, repaired.* Corollary 1 rests on Lemma 5 there. Its proof uses Lemma 1 there with `γ = 1/2`, which gives only a probability of about 1/2 that all starts agree. With the square root of the error `ε` of Lemma 1 for `γ`, they disagree with a probability of at most `2ε^(1/2)`, which is exponentially small as stated in Lemma 5.
