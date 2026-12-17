---
rg: 2
id: multiple-averages-converge-for-every-countable-group
kind: claim
title: Multiple ergodic averages of commuting actions converge in L² for every countable group, along every generating random walk, and every multiple correlation has exactly one mean
distinct_from:
  szemeredi-theorem-for-all-countable-groups: that is about recurrence, how often the return probability is large; this is about convergence of the averages, and about the uniqueness of the mean.
  mixing-implies-mixing-of-all-orders: that is about limits of correlations at infinity for mixing actions; this is about averages, for all actions.
---
Let `Γ` be a countable group. Let `T_1, ..., T_k` be measure-preserving actions of `Γ` on a probability space `(X, μ)` such that `T_i^g` and `T_j^h` commute for all `i ≠ j` and all `g, h ∈ Γ`. A group element acts on functions by `T^g f = f ∘ (T^g)^{-1}`, that is, `(T^g f)(x) = f(g^{-1}x)`. For bounded measurable functions `f_1, ..., f_k` let

    u(g) = T_1^g f_1 · T_1^g T_2^g f_2 · ... · T_1^g T_2^g ... T_k^g f_k,        g ∈ Γ.

There is no condition on `Γ`: it need not be amenable or sofic.

**Status.** Proved by hand on 2026-12-16. The proof is on the page `multiple-averages-converge-for-every-countable-group-proof`. A second reader has read all of it and found no gap; the review is in `research-reviews/`. A Lean version is in `incoming/multiple-averages/`. It has not been compiled yet.

**Theorem A.** Let `κ` be a probability measure on `Γ` whose support generates `Γ` as a group, and let `g_1, g_2, ...` be independent random elements with law `κ`. There is an `F ∈ L²(X, μ)`, which does not depend on `κ`, such that

    (1/N) Σ_{n=1}^N E[ u(h g_1 g_2 ... g_n) ]  ->  F      in L²(X, μ), uniformly in h ∈ Γ.

If `Γ` is amenable, the averages of `u(hg)` over `g ∈ F_i` converge to the same `F`, uniformly in `h`, for all finite sets `F_i` with `|F_i b Δ F_i|/|F_i| -> 0` for every `b ∈ Γ`.

**Theorem B.** Almost surely (the null set may depend on the actions and on `f_1, ..., f_k`), for every `h ∈ Γ`, `(1/N) Σ_{n=1}^N u(h g_1 g_2 ... g_n) -> F` in `L²(X, μ)`.

**Theorem C.** The functions `φ(g) = ∫ f_0 u(g) dμ`, for all systems and all `k`, form an algebra of bounded functions on `Γ` that is closed under translations from both sides and under inversion. On its uniform closure there is exactly one left invariant mean and exactly one right invariant mean, and they are the same.

**Theorem D.** Call an action weakly mixing if the functions with integral 0 in `L²(X, μ)` contain no invariant subspace of finite dimension except 0. If `T_{i+1}^g ... T_j^g` is a weakly mixing action for all `0 <= i < j <= k`, then `F` is the constant `∫f_1 dμ · ... · ∫f_k dμ`.

**The other convention.** Austin, Zorin-Kranich and Farhangi write `f ∘ T^g` where we write `f ∘ (T^g)^{-1}`; this turns `u(g)` into `u(g^{-1})`. For each fixed `h` the averages of `u((hg)^{-1})` also converge to `F`, by Theorem A for the inverse walk and the functions `S_j^{h^{-1}}f_j`, where `S_j^g = T_1^g ... T_j^g`; the limit is the same because the mean in Theorem C is invariant from both sides. But this is not uniform in `h`, not even for `k = 1`. For let the finitely supported permutations of the natural numbers act on `{0,1}^N`, and `f(x) = x_1 - 1/2`. For every finitely supported measure on the group there is an `h` for which the average is `x_n - 1/2` for some `n`, and the limit is 0.

**What it is for.** On a group that is not amenable there is no invariant mean on all bounded functions, so one cannot simply speak of the average of a function over the group. By Theorem C one can do so for all multiple correlations. The mean of `∫ f_0 u(g) dμ` defines a joining of `k+1` copies of the system, as Furstenberg's self-joinings do for amenable groups. The proof uses it in this way, for all groups at once. An application is on the page `two-commuting-actions-return-with-the-fourth-power`: for two commuting, jointly ergodic actions of any group, `μ(A ∩ T_1^g A ∩ T_1^g T_2^g A) > μ(A)^4 - ε` for a set of `g` that `K(ε)` translates cover, and this contains a statement about all finite groups.

**What was known.**
- `k = 1`: the mean ergodic theorem, and the unique invariant mean on weakly almost periodic functions (Ryll-Nardzewski).
- Amenable groups, convergence in `L²`: V. Bergelson, R. McCutcheon and Q. Zhang (1997) for `k = 2`; P. Zorin-Kranich for all `k` (*Norm convergence of multiple ergodic averages on amenable groups*, J. Anal. Math. 130 (2016), arXiv:1111.7292, from 2011), who extended the method of M. Walsh (arXiv:1109.2922); a second proof, together with recurrence, by T. Austin (*Non-conventional ergodic averages for several commuting actions of an amenable group*, J. Anal. Math. 130 (2016), arXiv:1309.4315). For `Γ = Z` and commuting transformations it is T. Tao's theorem (arXiv:0707.1117).
- All countable groups, weak mixing: V. Bergelson and R. McCutcheon (*Central sets and a non-commutative Roth theorem*, Amer. J. Math. 129 (2007), 1251-1275, Theorem 5.1) proved, under the hypothesis of Theorem D and for every group and every `k`, that the correlations tend to the product of the integrals along every minimal idempotent. **Theorem D is the version of their theorem for averages.** Neither of the two gives the other formally, but the induction is the same, and it gives Theorem D without Theorem A.
- All countable groups, recurrence: Bergelson and McCutcheon for `k = 2`, in the same paper. In its Section 5 they asked for `k` commuting actions of any group. S. Farhangi answered this, see `szemeredi-theorem-for-all-countable-groups`.
- All countable groups, means: Lemma 3.5 of Farhangi's paper (hexagonmath.org, 2612.01756v2) says that every mean on `Γ` that is stationary under a random walk whose steps take all values is invariant on the functions `∫ f_0 u(g) dμ`. One such mean is invariant on all of them at once. So **the existence of an invariant mean in Theorem C is already there**. The first half of our proof is also in the proof of that lemma: the induction by removing `T_1`, the Hilbert space made from the mean of `⟨u(ag), u(bg)⟩`, and the step from stationary to invariant vectors. The lemma does not say that two such means agree, that the left and the right mean are the same, or that averages converge. (For example, all stationary means on `Z` are invariant, but there are many of them.) The step from there to convergence is Section 4 of the proof.

So the weight is on Theorem A for groups that are not amenable and `k >= 2`: it extends the theorem of Zorin-Kranich and Austin to all countable groups, by known methods. Theorems B and C follow from it in a few lines. The proofs for amenable groups do not carry over word by word, because they use that the averages are nearly invariant under each single group element, and this property is amenability. For a random walk the averages are nearly invariant only under further steps of the walk. In a Hilbert space this is enough. We found no place in print where convergence is asked for groups that are not amenable.

**The idea of the proof.** The usual first step (van der Corput) works for a random walk as it does for a Følner sequence: replace the average by an average of averages. It shows that `R u` tends to 0 unless `f_k` correlates with a function that comes from an invariant vector `η` in the limit joining. Such a function can be written as a limit of averages over `b ∈ Γ` of products of the other functions. In this formula the operator `T_1^g...T_k^g` turns into the operators `T_1^g...T_j^g` with `j < k`, because the actions commute. All these averages together form *one* new system: the bounded functions of `b ∈ Γ` with values in `L^∞(X, μ)`, with a limit state. On it only `k-1` actions occur, and induction applies. The idea to pass to such a limit system in order to avoid all quantitative bookkeeping is known from proofs of Walsh's theorem. No extension of the original system is needed.

**With recurrence.** Let `f_0 = ... = f_k = 1_A` with `μ(A) >= δ > 0`, and let `m_A` be the mean of `φ_A(g) = ∫ 1_A u(g) dμ`. By Farhangi's Theorem 1.3, a preprint with a Lean proof that we did not run, `{g : φ_A(g^{-1}) > ε}` is an `IP*_r` set with `r` and `ε` that depend only on `k` and `δ`. (His theorem is for infinite groups; for a finite group use `Γ × Z`, where `Z` acts trivially.) By an argument in the same paper, `2^{r-1}` translates of an `IP*_r` set cover `Γ`. So `m_A >= 2^{1-r}ε`, a bound that depends only on `k` and `δ` and not on the group, the actions or `A`. By Theorem B the average of `φ_A` along almost every path of the random walk tends to `m_A`.

**Search** (2026-12-16), two separate searches taken together: this repository; the lists of OpenAI's preprints, Hexagon, nilradical.ai and the Palomar registry; DataCite, zbMATH and arXiv; the papers that cite Austin, Zorin-Kranich and Bergelson-McCutcheon, by title; about twenty web searches; the text of Farhangi's paper. All convergence theorems that we found assume that `Γ` is amenable. We found no earlier proof of Theorems A, B and C for other groups. One likely place could not be opened: *A selection of open problems*, Topology Appl. 156 (2009), 2674-2681. This is not a priority claim.

**The Lean version.** The files prove a statement about states on commutative normed algebras. The last file applies it to the algebra of bounded measurable functions with the integral as the state, whose Hilbert space is `L²(X, μ)`. So its final theorem, `multiple_averages_converge`, speaks only of a probability space, measure-preserving maps and integrals. It is Theorem A for random walks and real functions; Theorems B, C and D are not in it.
