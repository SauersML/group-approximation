---
rg: 2
id: treeable-group-that-is-not-strongly-treeable
kind: claim
title: "There is a finitely presented treeable group whose Bernoulli shift is not treeable; so treeable groups need not be strongly treeable, and they need not have fixed price"
distinct_from:
  torsion-free-hyperbolic-treeable-not-strongly-treeable: "That page uses the two propositions proved here. It gets a torsion-free hyperbolic example of the same kind, and a statement about free groups alone."
  treeability-goes-up-under-weak-containment: "That says that treeability passes from a free action to every free action that weakly contains it. This says that it need not hold for the Bernoulli shift, which is weakly contained in all."
  fpbs-rank-100-amalgam-has-no-fixed-price: "That group has a free action of cost close to 1 and is not amenable, so it is not treeable. The group here is treeable."
---

This page uses the preprint *A group without fixed price* (OpenAI, 5 October 2026; below **[FP]**, page `fpbs-rank-100-amalgam-no-fixed-price-citation`): Proposition 4.1 (cost of amalgams), Proposition 5.2 (random models) and Theorem 7.1 (ranks) as printed there, and the argument of Proposition 5.1, which is repeated here.

**Status, 2026-12-17.** Statement and proof were written by an AI agent. Two other AI agents refereed them, one for each part: one the group, Part 1 and the end, one the group and Part 2 together with the parts of [FP] that are used. Both say "correct"; the repairs they asked for are made. No human expert has read it. The Theorem is also proved in Lean, with nothing assumed: `GroupApproximation.Treeable.treeableNotStronglyTreeable` in the library of this repository. What is needed of [FP] is proved there as well, for a group built as on this page. For the same group Lean proves that the geometric dimension is 1 for one free action and more than 1 for the Bernoulli shift (`GroupApproximation.Treeable.geometricDimensionDependsOnTheAction`). No earlier answer was found (see the end).

A free probability measure preserving (pmp) action of a countable group is *treeable* if its orbit relation has a treeing. A group is *treeable* if one of its free pmp actions is treeable, and *strongly treeable* if all are.

**Theorem.** *There is a finitely presented treeable group `Γ` whose Bernoulli shift `[0,1]^Γ` is not treeable. The cost of this shift is at least 3, and `Γ` has a treeable free action of cost less than 3. So `Γ` is treeable, but it is not strongly treeable and does not have fixed price.*

## The printed questions

- D. Gaboriau, *Coût des relations d'équivalence et des groupes* (2000), Question VI.2: "Existe-t-il des groupes dont certaines actions seraient arborables et d'autres non ?" Yes. (In that paper a *group* is called "arborable" if *all* its free actions are, so the word there means strongly treeable.)
- A. Alvarez and D. Gaboriau, *Free products, orbit equivalence and measure equivalence rigidity*, arXiv:0806.2788, Question 2.5: "Are there groups with both treeable and non-treeable free p.m.p. actions?" Yes.
- D. Gaboriau, lecture notes *Around the orbit equivalence theory, measure equivalence, cost and l^2 Betti*, version of 3 October 2025, Question 2.61 (Strong Treeability Problem): "Can you find treeable but non-strongly treeable groups?" Yes, in the sense of existence.
- C. Conley, D. Gaboriau, A. Marks, R. Tucker-Drob, arXiv:2104.07431, Question B.2, on the classes BST, MST, ST, T of Borel strongly, measure strongly, strongly treeable and treeable groups: "Which of these containments, if any, are strict?" ST is strictly contained in T. We say nothing about the other two.
- A. Kechris, *Global aspects of measure preserving equivalence relations and graphs*, New Zealand J. Math. 52 (2021), Problem 14.15: "If E is treeable and F is a class-bijective factor of E, is F treeable?" No. Kechris notes that a yes would make every treeable group strongly treeable: let `a` be a treeable free action of `Γ` and `b` the Bernoulli shift. Then `E_{a x b}` is treeable, since a treeing of `E_a` lifts, and `E_b` is a class-bijective factor of it.
- S. Popa, D. Shlyakhtenko, S. Vaes, arXiv:1811.06929, call a relation *weakly treeable* if it is a class-bijective factor of a treeable one, and show that every treeable group is strongly treeable exactly if for orbit relations of free actions weakly treeable implies treeable (Proposition 6.4). So the orbit relation of the Bernoulli shift of `Γ` is weakly treeable and not treeable.
- S. Popa and D. Shlyakhtenko, arXiv:1805.10707, Section 4.5, write that the class of treeable groups "conjecturally coincides with the class of strongly treeable (or even OE-free) groups". It does not.

All actions are right actions. `R_L` is the orbit relation of a subgroup `L`; `C` is cost.

## The group

[FP] has a constant `η > 0`, namely `η = α/100`, where `0 < α < 1/200` and `K α^3 < 1/2` with `K = e^{96} 96^{99} / 95^{95}`. Let `N ≥ 2/η` be an integer (so `N ≥ 2`). Let `A` be the free group on

`a_k`, `b_{k,1}, ..., b_{k,100}` (`1 ≤ k ≤ N`) and `c`; its rank is `101N + 1`. Put

`g_k = a_k b_{k,1} a_k b_{k,2} ... a_k b_{k,100} c`   (100 letters `a_k`, one letter `c`),

`J` = the subgroup generated by all `b_{k,i}` and all `g_k`   (`101N` generators).

Let `C_M` be cyclic of order `M ≥ 101N`, and

**`Γ = A *_J (J × C_M)`**, that is, `A` and one more generator `t` with `t^M = 1`, `[t, J] = 1`.

*A second basis of `A`.* Put `u_{k,0} = 1`, `u_{k,i} = u_{k,i-1} a_k b_{k,i}` for `1 ≤ i ≤ 100`. So `g_k = u_{k,100} c`. As `b_{k,i} = a_k^{-1} u_{k,i-1}^{-1} u_{k,i}`, the elements `a_k`, `u_{k,i}` (`1 ≤ i ≤ 100`), `c` are a free basis of `A`. So we can let them act by any automorphisms that we like.

*Size.* The conditions on `α` give `α < 1.7 · 10^{-17}`. So `N` is larger than `10^{19}`, and the rank of `A` is larger than `10^{21}`. No attempt was made to make them small.

## Part 1. In one free action, `J` is a free factor and the rest costs 1

**Proposition 1.** *`A` has a free pmp action with `R_A = R_J * S`, where `S` has a treeing of cost 1. Also `J` is free of rank `101N`.*

*Idea.* The path that spells `g_k` from a point `z` ends at a `J`-equivalent point. It has 101 steps outside `J`. If 100 of them are known to stay in a relation that contains `R_J`, so does the last. We choose the action such that very few steps, of total measure 1, give all others in this way.

*Letters and rows.* Let `A` act on a probability space `X`. A *letter* is a pair `(a_k, x)` or `(c, x)` with `x` in `X`; it stands for the step from `x` to `x a_k` or `xc`. The *row* `(k, x)` is the list of the 101 letters `(a_k, x u_{k,i})`, `0 ≤ i ≤ 99`, and `(c, x u_{k,100})`. These are the steps outside `J` on the path that spells `g_k` from `x`.

*Claim.* We can choose the action, a level in `{0, 1, 2, ...}` for each letter, and in each row one place, its *top*, such that

(a) the letter at the top has a larger level than the letters in all other places of the row;
(b) every letter of level at least 1 is at the top of a row;
(c) the letters of level 0 have total measure 1.

*Proof of the claim.* Let `ε = 1/(2N)`, `q = 1 - ε`. Let `X = [0,1]`, and for each `k` let `P_k` be a copy of `[0,1]`, the space of the rows of type `k`. None of the spaces has atoms. Independently give a row the level `m ≥ 1` with probability `ε q^{m-1}`, and the *kind* `c` with probability `ε`, else the kind `a`.

Letters `(a_k, x)`: level `m ≥ 0` with probability `ε q^m`.
Letters `(c, x)`: split the space `X` of these into a part of measure `1 - Nε = 1/2`, level 0, and `N` parts `D_1, ..., D_N` of measure `ε`; in `D_k` the level is `m ≥ 1` with probability `ε q^{m-1}`.

So (c) holds: `Nε + (1 - Nε) = 1`. Now choose measure preserving bijections `β_{k,i}` from `P_k` to `X`; `β_{k,i}` says which letter the row has in the place `i`.

- `0 ≤ i ≤ 98`: rows of level `m` go to letters `(a_k, ·)` of level `m - 1`. Both have measure `ε q^{m-1}`.
- `i = 99`: rows of kind `a` and level `m` go to letters `(a_k, ·)` of level `m`; both have measure `q · ε q^{m-1} = ε q^m`. This is the top. Rows of kind `c`, of measure `ε`, go to the letters of level 0, of measure `ε`.
- `i = 100`: rows of kind `c` and level `m` go to the letters of level `m` in `D_k`; both have measure `ε · ε q^{m-1}`. This is the top. Rows of kind `a`, of measure `q`, go to the letters `(c, ·)` outside of `D_k`, also of measure `1 - ε = q`, by the monotone map: put both sets in the order of the level and map one to the other in this order. The level falls if for every `m ≥ 1` the rows of level at most `m` have no larger measure than the letters of level at most `m - 1`: `q(1 - q^m) ≤ (1 - Nε) + (N-1)ε(1 - q^{m-1}) = q - (N-1)ε q^{m-1}`, that is `(N-1)ε ≤ q^2`. The left side is less than `1/2`, and `q^2 ≥ (3/4)^2 > 1/2`.

(a) and (b) are clear from this list. Identify `P_k` with `X` by `β_{k,0}`, and let `u_{k,i}` act as `β_{k,i} β_{k,0}^{-1}`. Let `a_k` and `c` act in any way, for example trivially. ∎

*Proof of Proposition 1.* Let `Y` be a free pmp action of `A` and `Z = X × Y`, a free action. Let `E` be the set of the edges `{z, za_k}`, `{z, zc}` for which the letter `(a_k, x)` or `(c, x)`, `x` the first coordinate of `z`, has level 0. By (c) its cost is 1. Let `Q = R_J ∨ E`. By induction on the level of the letter, all pairs `(z, za_k)` and `(z, zc)` are in `Q`: let the letter of the step have level at least 1. It is at the top of a row `(k, x')`, in the place `i`. Let `z' = z u_{k,i}^{-1}`. The path that spells `g_k` from `z'` consists of steps in `R_J` and of steps with the letters of this row, and the step in question is one of them. All others are in `Q` by induction, and `(z', z'g_k)` is in `R_J`. So the step is in `Q`. Hence `Q = R_A`.

The `101N` generators of `J` and `E` together are a graphing of `R_A` of cost `101N + 1`. This is the rank of `A`, hence the cost of `R_A` (Gaboriau 2000, Corollaire 1). A graphing that attains the cost, if this is finite, is a treeing (Gaboriau 2000, I.11). So it is a treeing. This gives both statements. ∎

**Corollary.** *`Γ` has a treeable free pmp action of cost `2 + (101N - 1)/M < 3`.*

The induction on the level in the proof of Proposition 1 has the same pattern as [FP, Proposition 2.4], where a height coordinate gives free actions of cost close to 1. The idea is older: A. Poulin and K. Wróbel (*Cost of one-relator groups*, arXiv:2606.23506, first version of 22 June 2026, Theorem 3.4) use a free action that counts how far one has advanced, and leave out nearly all edges with one label if the relation is not a proper power, because the relation recovers them one after the other. They note that this gives no upper bound for the Bernoulli shift (Remark 3.6), and they have no treeings there. Here the letters of level 0 have measure exactly 1, and so the graphing has no cycles.

Proposition 1 says that `J` is a measure free factor of `A`. That amalgams over a measure free factor stay treeable is known: D. Gaboriau, math/0503181, Theorem 3.6, and in the form needed here J. Alonso, arXiv:1202.0571, Theorem 2.18. We give the argument for completeness, and to have the cost.

*Proof.* Let `Γ` act on `W`, the product of the action co-induced from `A` on `Z` and a Bernoulli shift. It is free. The co-induced action consists of the maps `f: Γ → Z` with `f(γa) = f(γ)a` for `a` in `A`, and `f ↦ f(1)` commutes with `A`; so there is an `A`-map from `W` to `Z`. Pull `S` back: `R_A = R_J * S` on `W`. Let `B = J × C_M`. Then `R_Γ = R_A *_{R_J} R_B = S * R_B`. Now `R_B` is treeable: let `D` be a set with one point in each orbit of `C_M`, of measure `1/M`. `J` commutes with `C_M` and meets it trivially, so it acts freely on `W/C_M = D`, with the orbit relation `R_B|_D`; so this has a treeing of cost `101N/M` (in the measure of `W`). Join each point outside of `D` to the point of `D` in its `C_M`-orbit, cost `1 - 1/M`. Together with the treeing of `S` this is a treeing of `R_Γ` of cost `1 + 101N/M + 1 - 1/M`. ∎

## Part 2. The Bernoulli shift has cost at least 3

*Idea.* If we add `c` to `J`, the rest can only get cheaper. But `J` and `c` together generate the free product of `<c>`, the `<b_{k,100}>` and `N` copies of the subgroup of [FP], one in each of `N` free factors of `A`. In [FP] the rest costs at least `η` in the Bernoulli shift. The `N` copies do not help each other. So the rest costs at least `Nη` here.

Let now `X = [0,1]^Γ`, and let `δ` be the infimum of the costs of all edge sets `E` in `R_A` with `R_J ∨ E = R_A`. `Γ` is finitely generated and `J` is infinite. So [FP, Proposition 4.1] (for every such amalgam `A *_J B`) gives

`C(R_Γ) ≥ 1 + δ`.

**Proposition 2.** *`δ ≥ Nη ≥ 2`. The same holds for the action of `A` on `Ω^A`, for every standard probability space `Ω` whose measure is not a point mass.*

*Proof.* Let `V` be a finite set with an action of `A`, `n = |V|`. For `1 ≤ k ≤ N` let

`D_k(V) = < x_{k,v} (v in V) | x_{k,v} x_{k, v u_{k,1}} ... x_{k, v u_{k,99}} = 1 (v in V) >`,

and let `D(V)` be the free product of the `D_k(V)`. For the letters of the first basis put `θ(v, a_k) = x_{k,v}`, `θ(v, b_{k,i}) = 1`, `θ(v, c) = 1`. As `A` is free, this extends to a map `θ: V × A -> D(V)` with `θ(v, gh) = θ(v, g) θ(vg, h)`. We have `θ(v, g_k) = x_{k,v} x_{k, vu_{k,1}} ... x_{k, vu_{k,99}} = 1`. **So `θ(v, j) = 1` for all `j` in `J`.**

(i) *Rank.* The group `D_k(V)` is the group `D_V` of [FP, Section 5] for the free group on `a_k`, `b_{k,1}, ..., b_{k,99}`. Let the second basis of `A` act on `V = {1, ..., n}` by independent uniform permutations. By [FP, Proposition 5.2 and its proof] the following holds with probability tending to 1 as `n -> ∞`, for each `k` and so for all `N` of them together: the rows of `D_k(V)` have the expansion property of [FP, Theorem 7.1], the number `b` of bad rows satisfies `100b ≤ αn`, and `αn ≥ 1`. Then `rk D_k(V) > ηn` by that theorem. And for each fixed `g ≠ 1` in `A` the expected number of fixed points is `o(n)`. Number the elements `g ≠ 1` of `A`. At stage `j` choose `n` so large that by Markov's inequality, with positive probability, all this holds and each of the first `j` elements has at most `n/j` fixed points. So there is a sequence `V_1, V_2, ...` with `n -> ∞`, `rk D_k(V) > ηn` for all `k`, and with `o(n)` fixed points for each `g ≠ 1`. By Grushko's theorem

`rk D(V) = Σ_k rk D_k(V) > Nηn`.

(ii) *Transfer* (the argument of [FP, Proposition 5.1]). As an `A`-space, `[0,1]^Γ = Ω^A` with `Ω = [0,1]^{A\Γ}`. We write `X` for `Ω^A`. The proof uses only that this action is a Bernoulli shift and essentially free. It is free because each `g ≠ 1` in `A` has infinite order and the measure of `Ω` is not a point mass. There are sets `E` of finite cost with `R_J ∨ E = R_A`, for example all edges `{x, xa_k}`, since `J` and the `a_k` generate `A`. Let `E` be one. Split `E` into pieces `x -> x h_l` on sets `L_l`, `l = 1, 2, ...`, with `Σ μ(L_l) = C(E)`. Let `τ > 0`. For almost every `x` and each `k` there is a path from `x` to `x a_k` of steps in `J` and pieces of `E` or their inverses. By freeness the product of its steps is `a_k` in `A`. Finitely many of these path types suffice for all `x` outside a set of measure `τ`, for all `k`. Replace the finitely many sets `L_l` that occur in them by sets `L'_l` that depend on finitely many coordinates, so close, compared with the number of times that `l` occurs in the chosen types, that now the types suffice outside a set of measure `2τ`, and `Σ μ(L'_l) ≤ C(E) + τ`. All this depends on the coordinates in one finite set `F` in `A`.

Take `V` from (i) and independent random points `ω_v` of `Ω`, `v` in `V`. For `v` in `V` let `ξ_v = (ω_{vg})_{g in A}`. Then `ξ_{vh} = ξ_v h`. For all but `o(n)` points `v` the elements `vg`, `g` in `F`, are different, and then `ξ_v` has on `F` the law of `X`. Consider in `D(V)` the elements `θ(v, h_l)` for all `v`, `l` with `ξ_v` in `L'_l`, and all `N` elements `x_{k,v}` for the `v` for which for some `k` no path type works at `ξ_v`. The expected number is at most `(C(E) + τ + 2τN)n + o(n)`. They generate `D(V)`: if a path type for `a_k` works at `ξ_v`, then `x_{k,v} = θ(v, a_k)` is the product of the values of `θ` on its steps; steps in `J` have the value 1, the others are on the list, or their inverses are. So `Nη ≤ C(E) + τ + 2τN` for all `τ > 0`, and `Nη ≤ C(E)`. ∎

## End of the proof

The Bernoulli shift of `Γ` has cost at least `1 + δ ≥ 3`. The action in the Corollary is treeable and has cost less than 3. Two treeable free pmp actions of the same group have the same cost: a treeing of a free action realizes the cost of the group (Gaboriau 2000, Proposition VI.21). So the Bernoulli shift is not treeable. ∎

The same proposition says that strongly treeable groups have fixed price. So it was known that a treeable group without fixed price would answer the question.

With `treeability-goes-up-under-weak-containment`: no invariant random tree on `Γ` is weakly contained in the Bernoulli shift of `Γ`.

**Open.** Is there a small example?

## What was searched (17 December 2026)

By another AI agent: all 9052 arXiv papers since 4 October 2026 in six fields by title and abstract (105 of them in full text), the papers that cite 14 sources, HAL, zbMATH, GitHub, home pages and seminars, about 25 web searches in English and French. It found no earlier answer. Four texts draw conclusions from [FP]; none of them speaks of treeable groups. A second search on the same day found a fifth, D. Goel (*Hyperbolic groups break Abért-Nikolov's (2012) cost multiplicativity at every index*, preprint, 13 December 2026, https://doi.org/10.5281/zenodo.25185506, Theorem A): torsion-free hyperbolic groups whose free actions attain all costs in an interval. It does not speak of treeable groups either, and none of the free actions of its groups is treeable, since their first L^2-Betti number is 0 and they are not amenable. The quotations above were read in the sources. Not opened: MathOverflow and some theses. So this means "not found", not "new".
