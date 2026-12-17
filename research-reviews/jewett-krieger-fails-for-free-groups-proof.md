VERDICT: correct
REVIEWER: qi-reader-3
PROVER: deep-dynamics

Review of the drafts of 16 December 2026: claim, sha256 beginning `db6c75a26b07`; proof, `c83c5a1bd759`. An earlier version without Theorem 4 (`fced5ba876df`, `5bf574bed342`) was read first; compared with it, the proof page has a new proof of Theorem 2 and a new Section 7, and nothing else changed. Read line by line, by hand. Another reader works separately; I have not seen or discussed that reading.

## In short

Theorems 1, 2, 3 and 4 and the example of Section 6 are proved as stated. I found no gap. The printed question is quoted word for word, and Theorem 1 answers it: no. All suggestions below are about the text.

## Where I pressed

- **The sets `A_n` are only measurable (Lemma 1).** This does no harm. The proof never uses the sets inside of `Y`. The limit of the means over `A_n` is an invariant mean on `L^∞(X)`; restricted to the continuous functions on `Y` it is an invariant positive functional with value 1 at 1. By Riesz it is an invariant regular probability measure, so it is `ν`. As this holds for every ultrafilter, the sequence itself converges. The sign conventions are right: `∫_A gh = ∫_{g^{-1}A} h`.
- **Theorem 2, in the new form.** The estimate `|1_{γ = i} − f_i| ≤ 1 − t ≤ d` holds for the index of the largest value and for all others. The function `d` is continuous, so Lemma 1 applies to it; this is the point that makes the measurable map `γ` harmless. The product over `F` changes by at most the sum of the changes of its factors. The errors add up to `(2|F||K| + 1 + |F|)δ`.
- **Lemma 2.** The error `o(1)` may depend on `h`, since the lemma is used for one function at a time. Passing from continuous functions to `L²` is right.
- **The action of Section 2.** `μ(P_n) = μ(Q_{n+1}) = q_n`, `Q_1` is empty, and `D_n` fits into the copy of `D` for all `n ≥ 1` (for `n = 1`: `9/64 ≤ 1/6`). `θ` is an involution, so `T` restricted to `G_1` is an action, and the free product needs no relation between the two parts. In (a) the exceptional set for one letter is contained in `D_n ∪ g^{-1}·D_n`, and the shift preserves the measure of `V_n`, so the bounds add up along a word.
- **Ergodicity.** `G_2` is infinite, so its shift on `V_n` is mixing, and it is not changed by `θ`. The element `g_0` carries `Q_{n+1}` into `V_n`, because `g_0·P_n` misses `D_n`. This links all copies.
- **Freeness.** It comes from the second factor `W`. The product stays ergodic, because `L²(W)` without the constants has no invariant subspace of finite dimension except 0.
- **The gap inside of `A_n`.** The functions with integral 0 on a Bernoulli shift are a sum of `ℓ²(G/K)` with `K` finite. So (2) is the theorem of Kesten and Hulanicki. The share of `A_n` on which `T` and the shift differ is of order `4^{-n}`, which is enough for bounded `h`.
- **No gap in `X × W`.** The quotient is at most `16 k(g) 4^{-n}`. Right.
- **"Every factor with a model has spectral gap."** Right. A factor of `X` inherits the inequality for functions `f∘π`, and only these are used. `S` and `c` do not depend on the factor.
- **Quotients.** With the subgroup `Γ_1` that maps isomorphically onto the free group, `V` and `W'` are both Bernoulli shifts of `Γ_1`. The base of `W'` may be an infinite product, which does not matter for the decomposition of `L²`. The gap holds with `S ⊂ Γ_1`, and this is a finite subset of `Γ`.
- **Finite index.** I computed both formulas for `t_i s t_i^{-1}` and `t_i t_j^{-1}` again. The factor `k` appears because a value on one of the `k` sheets is at most `k` times the mean. The bound for the variance is right. The induced action is free and ergodic, and the sets `A'_n` are asymptotically invariant.
- **All cases of the first item.** One factor infinite: Section 2. Both finite and not both of order 2: the kernel of the map onto `G_1 × G_2` is free of rank `(|G_1| − 1)(|G_2| − 1) ≥ 2` and has finite index.
- **Theorem 3.** The uniqueness of the invariant mean and the certificates are right. The algebra is separable, unital and invariant, and it contains the functions `k_i` of its certificates. So the invariant state is unique already on the algebra. It is dense in `L²(X)`, so the model is isomorphic to `X`, and its space is compact and metrizable.
- **Section 6.** Right. The action is not free, so it does not contradict the theorem for amenable groups.

## Theorem 4

- **Means against measures.** An invariant mean may live on sets of arbitrarily small measure, and no density belongs to it. The proof never treats it as a measure on `X`. It uses the mean only on functions `ψ∘β^G` of finitely many coordinates, where it gives a true invariant measure `β(m)` on `K^G`. And it replaces the mean by densities `φ` in `L¹`, which are weak-* dense, with the convexity argument of Day and Namioka. This is exactly what is needed, since only one number `m(h)` and finitely many group elements have to be kept.
- **From densities to sets.** The three integrals over the level sets are right. By Markov's inequality the bad levels have probability at most `δ` and spoil the mean of `E_{A(t)}(h)` by at most `δ||h||_∞`. So one level is good for both conditions. The sets may be very small; this does no harm, because all later estimates are relative to `μ(A_n)`.
- **The separation step.** Step 1 is right. `λ_0` is extreme because `X` is ergodic, and this is the only place where ergodicity is used. The functional `ρ` is positive, has barycenter `λ_0`, and is therefore the point mass. That a continuous affine function on `M` is a uniform limit of functions `λ ↦ ∫ψ dλ` is standard.
- **The change is small.** `Ψ(α)` exceeds the infimum of `Ψ` by at most `2τ`. Ekeland's principle with distance `8τ` has the slope `2τ/8τ = 1/4`, as in (3). The space of maps is complete and `Ψ` is continuous. So `μ{β ≠ α} ≤ 8τ < ε`.
- **The contradiction.** Gluing `γ` into `A_n` changes the value of `ψ∘β^G` in a wrong way only on `B_n`, and `μ(B_n)/μ(A_n) → 0` because `E` is finite. The gain is at least `(1 − 5τ − o(1))μ(A_n)`, the allowed gain is at most `μ(A_n)/4`. With `τ ≤ 1/10` this is a contradiction. The size of `A_n` cancels, which is the point of the proof.
- **From 2 to 1.** Right. The means `lim_ω E_{A_n}` are invariant, and since the bound holds for every ultrafilter, it holds for all large `n`.

**An addition worth making.** Part 2 speaks of invariant means on `L^∞(X)`, not of a model. If `G` is not amenable, an invariant measure on a model need not come from such a mean, so the words "Jewett–Krieger up to `ε`" are not yet justified by the page. But they are true, and the proof is short. Part 2 is equivalent to:

2'. *For all `α`, `F`, `ε` there are a model `Y` of `X` on a compact metric space and a continuous `β: Y → K` with `μ{β ≠ α} < ε`, such that `| ν{β^F = w} − μ{β^F = w} | < ε` for every invariant probability measure `ν` on `Y` and all `w`.*

*Proof.* From 2' to 2: a mean on `L^∞(X)`, restricted to `C(Y)`, is an invariant probability measure on `Y`. From 2 to 2': let `h` be the indicator function of `{β^F = w}`. The set of invariant means is weak-* compact, so `|m(h) − ∫h| ≤ ε' < ε` for all of them. The distance of `h − ∫h` from the span of the functions `k − gk` in the real space `L^∞(X)` is the maximum of `ℓ(h − ∫h)` over invariant functionals `ℓ` of norm at most 1. The positive and negative parts of `ℓ` are multiples `a m_1`, `b m_2` of invariant means with `a + b ≤ 1`, so this distance is at most `ε'`. So there are finitely many `k_i` and `g_i` with `||h − ∫h − Σ (k_i − g_ik_i)||_∞ < ε`. Take the separable invariant algebra generated by the indicator functions of the sets `{β = a}`, these `k_i` for all `w`, and a countable set that is dense in `L²(X)`. On its spectrum every invariant measure `ν` satisfies `|ν(h) − ∫h| < ε`. ∎

## The question

I opened arXiv:2305.00248 (version 1, the only one). Section 5.2, Question 5.4 (Seward): "Do we have uniquely ergodic topological models for every measure-preserving group action of a free group?" The quotation is exact, and so is the remark on ergodic actions. In B. Weiss, arXiv:2501.04445, the theorem is for free ergodic actions of countable amenable groups, as the page says.

## Suggestions

1. Add 2' to Theorem 4, with the proof above or a better one.
2. In the title, "for an action of any countable group" should be "for an ergodic action of any countable group".
3. Give the number of the question: 5.4.
4. Say what "isomorphic" means if `Y` is not metrizable: an isomorphism of the measure algebras that respects the action. The proof works with this, since only `f∘π` as an element of `L^∞(X)` and the density of `C(Y)` in `L¹` are used.
5. Say that the model in Theorem 3 is not claimed to be minimal, nor free as a topological action. For `Z` one gets a strictly ergodic model by passing to the support of `ν`. For a group that is not amenable this argument breaks down, because a closed invariant subset need not carry an invariant measure. Readers will think of strictly ergodic models when they see the names Jewett and Krieger.
6. Under "What stays open": free ergodic actions of amenable groups and actions with spectral gap reappear in their almost invariant parts because they have models and Theorem 2 applies. One could say so.
7. In Step 3, say with which error part 1 is applied: `τ / (||ψ||_∞ |K|^{|E|})`. And give a reference for Ekeland's principle (1974).
8. The status line can now name one reader.

## Not checked

- Under the attempts: the statement that a gluing at most doubles the constant, and the item on adding the penalties.
- The papers of Rosenblatt, Schmidt, Kesten, Hulanicki and Ekeland were not opened. Everything taken from Rosenblatt and Schmidt is proved on the page.
- Whether the results are new. I made four web searches, three on Theorems 1 to 3 and one on Theorem 4. They found the question, but no answer and nothing like Theorem 4. Few searches are weak evidence.

## Names and versions on main

- `jewett-krieger-fails-for-free-groups`: sha256 `5a414fabef2fb224cb41b532f897b15b941486136d2825302c1f729a8a62cb45`

The hashes at the top of this review belong to the drafts that were read. Added on 17 December 2026, after this review, and not read by its reader: the paragraph on the theorem of Glasner and Weiss, the paragraph 'Credit for the plan', and the changed sentences before the first one and in 'The printed question', 'Status' and 'Search'. Another AI agent read these passages and compared them with the sources. The proof page did not change. Later on the same day the link to the paper and the further attempts of 2026-12-17 were added to the claim page, and one sentence in its Status; the reader of this review has not read them.

Later on 17 December 2026 a credit was added on the claim page, to a theorem of Cecchi-Bernales, Cortez and Gómez on residually finite groups. The reader has not read this sentence. No statement changed.
