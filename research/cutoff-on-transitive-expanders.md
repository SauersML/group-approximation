---
rg: 2
id: cutoff-on-transitive-expanders
kind: claim
root: true
title: "The lazy random walk on every sequence of transitive expanders of bounded degree has cutoff (open; for Cayley graphs it has whenever the entropy of the walk grows linearly until it is nearly full)"
---

**In plain words.** A random walk on a network forgets where it started. On many networks this happens suddenly: for a long time the walk is clearly not mixed, and then, within a comparatively short time, it is. This is called cutoff. An expander is a sparse network without bottlenecks. If an expander also looks the same from every vertex, must the walk on it mix suddenly?

**Status.** Open, as far as our searches of 16 December 2026 show. This page does not solve the question. The title is the answer "yes"; nobody claims it.

* **Proved here.** On Cayley graphs that are expanders of bounded degree there is cutoff whenever the entropy of the walk grows linearly until it is nearly full (observation 3). In the `L²` distance there is cutoff on every sequence of transitive expanders. The proofs are short and elementary. They were written by an AI agent. A second AI agent read them line by line on 17 December 2026 and found no error. No human expert has checked them, and we make no claim that they are new.
* **Open.** Total variation cutoff on Cayley graphs when the growth of the entropy slows down, at the scale `log n`, before the entropy is nearly full. For transitive graphs that are not Cayley graphs we prove nothing about total variation.
* **Failed, for mathematical reasons** (see "Attempts"). Bounding the information content by independent blocks is too weak once the entropy slows down. The estimate for collision entropy says nothing about typical events. We found no group in which one rare short word spoils the cutoff.

## The question

Asked in D. Levin, Y. Peres, E. Wilmer, *Markov Chains and Mixing Times*, second edition (2017), Chapter 26, Question 5: given transitive graphs of degree `Δ ≥ 3` with spectral gap bounded away from zero, must the lazy random walks have cutoff? The book names no author for the question. E. Lubetzky and A. Sly state it for the simple random walk as Conjecture 6.1 of [arXiv:0812.0060](https://arxiv.org/abs/0812.0060); it is usually credited to Yuval Peres (2004).

## What is known

Read by us, at least in the parts used here:

* **Abelian groups.** G. Blachar, J. Hermon, J. Salez, [arXiv:2611.23180](https://arxiv.org/abs/2611.23180) (November 2026). If the inverse jump probabilities are at most of order `log |G|`, cutoff holds exactly when the relaxation time is of smaller order than the mixing time. This fails for degrees slightly above `log |G|`. Abelian groups have no expanders of bounded degree, so the question itself is not touched.
* **Random generators.** H. Zhu, [arXiv:2610.41347](https://arxiv.org/abs/2610.41347) (October 2026, second version November). For every finite group, a number `k ≥ 2^14 log |G|` of random generators with `log k = o(log |G|)` gives cutoff with high probability. The degree is again unbounded.

Known to us only from search results, not read in full:

* Yes for Ramanujan graphs (Lubetzky, Peres, *Cutoff on all Ramanujan graphs*) and for random regular graphs (Lubetzky, Sly, arXiv:0812.0060).
* No without symmetry: Lubetzky and Sly, [arXiv:1003.3515](https://arxiv.org/abs/1003.3515), have cubic expanders without cutoff, and mention earlier ones of Peres and Wilson. None of them is transitive.
* F. Pedrotti and J. Salez, [arXiv:2607.05345](https://arxiv.org/abs/2607.05345) (July 2026): a local form of the product condition implies cutoff. We do not know whether it can be checked on transitive expanders.
* J. Salez's lecture notes, [arXiv:2508.21055](https://arxiv.org/abs/2508.21055), list the question as open.

## The question is only about total variation

In the `L²` distance cutoff is automatic, for every transitive expander sequence. On a transitive graph with `n` vertices the squared `L²` distance to uniform after `t` lazy steps is the same from every start, namely `R(t) = Σ_(i≥2) λ_i^(2t)` with the eigenvalues `0 ≤ λ_i ≤ 1-γ`. So `R(t+s) ≤ e^(-2γs) R(t)`, and `R` falls from `M` to `1/M` within `O(1 + log(M)/γ)` steps. This happens at a time of order `log n`, since `R(t) + 1 ≥ n (2Δ)^(-2t)`. This is well known in substance; G.-Y. Chen and L. Saloff-Coste have general theorems of this kind (not read by us). The total variation distance can become small much earlier, and there the argument says nothing.

## Four observations for Cayley graphs

Let `G` be a group of order `n` with a symmetric generating set of size `Δ`, `(X_t)` the lazy walk from the identity, `p_t` its law, `γ` its spectral gap, `L = log(2Δ)`. Put `f_t = -log p_t(X_t)`, so `E f_t = H(X_t)` is the entropy, and `0 ≤ f_t ≤ Lt`. Let `d(t)` be the total variation distance to the uniform law, and for `0 < ε < 1` let `a(t) = P(f_t ≤ (1-ε) log n)`.

**1. Only the information content matters.** `d(t) ≥ a(t) - n^(-ε)`, and `d(t+s) ≤ a(t) + ½ n^(-ε/2)` for `s ≥ (ε/γ) log n`.

*Proof.* The set `{p_t ≥ n^(-1+ε)}` has at most `n^(1-ε)` elements and carries mass `a(t)`. This is the first bound. For the second, let `q` be `p_t` restricted to the complement. Then `Σ q² ≤ n^(-1+ε)`, and `s` further steps shrink the distance of `q` from its mean in `ℓ²` by the factor `e^(-γs) ≤ n^(-ε)`. By Cauchy-Schwarz this part contributes at most `½ n^(1/2) n^((-1+ε)/2) n^(-ε)`. ∎

**2. Too much information is unlikely.** If `k` divides `T`, then `P(f_T ≥ k H(X_(T/k)) + ηT) ≤ L²/(kη²)`.

*Proof.* `p_(s+t)(xy) ≥ p_s(x) p_t(y)`, so `f_T` is at most a sum of `k` independent copies of `f_(T/k)`. Each has variance at most `(LT/k)²`. Use Chebyshev's inequality. ∎

**3. Linear entropy gives cutoff.** Consider a sequence with `Δ` fixed, `n → ∞`, `γ` bounded below. If there is `c > 0` with `H(X_(τ log n)) / log n → min(cτ, 1)` for every `τ > 0` (times rounded), then there is cutoff at time `(1/c) log n`.

*Proof.* Let `cτ < 1`, `T = τ log n`, `m = H(X_T)`. For fixed `k` both `k H(X_(T/k))` and `m` are `cτ log n + o(log n)`. By 2, for fixed `η` and large `n`, `E(f_T - m)_+ ≤ 2ηT + L³T/(kη²)`. Letting `k → ∞` and then `η → 0`, this is `o(log n)`, and `E|f_T - m| = 2E(f_T - m)_+`. So `f_T / log n → cτ` in probability. By 1 with small `ε`, `d(T) → 1`. For the other side take `τ = (1-δ)/c` and `ε = 2δ`: then `a(T) → 0`, and by 1 the walk is mixed after `O(δ log n)` further steps. Let `δ → 0`. ∎

So in a Cayley counterexample the entropy must slow down by a constant factor at the scale `log n`, before it is nearly full. A slowdown alone does not destroy cutoff.

**4. Collision entropy does not see short insertions.** Let `w` be a product of `ℓ` generators, `s, t ≥ ℓ`, and let `Y` be an independent copy of the walk. The collision probability `Σ_x P(X_s w Y_t = x)²` lies between `(2Δ)^(-2ℓ)` and `(2Δ)^(2ℓ)` times `p_(2s+2t)(e)`, which is the same quantity without `w`.

*Proof.* By symmetry of the walk it equals `Σ_z p_(2s)(z) p_(2t)(w^(-1) z w)`. A walk may begin with `w` and end with `w^(-1)`, so `p_(r+2ℓ)(z) ≥ (2Δ)^(-2ℓ) p_r(w^(-1) z w)`. Use this with `r = 2s-2ℓ` for the lower bound and with `r = 2t` for the upper one. Return probabilities of the lazy walk decrease in time. ∎

This does not settle the matter, because collision entropy is governed by unlikely events and cutoff by typical ones.

## Attempts

* **A proof through concentration of `f_T`.** By 2 the upper tail is under control once the entropy is linear. When the entropy bends, the bound in 2 lies above the mean, and we have no argument that excludes a random `f_T`. Observation 4 is the version of the missing step for collision entropy. We could not carry it over to Shannon entropy.
* **A counterexample through rare events.** To make `f_T` random at scale `log n`, something that happens about once in `log n` steps must change it by order `log n`. With bounded degree and equal weights, one candidate is a fixed word of length of order `log log n`. We looked for a group in which one such word restarts the growth of entropy while typical words do not, and found none. When the relations hold for all words without the pattern, whatever their length, they force the same relations for words with it. This is a heuristic remark, not a theorem.
