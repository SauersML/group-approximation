---
rg: 2
id: nonsofic-f-x-f-actions-have-lipschitz-certificates
kind: claim
title: An action of a product of two free groups is nonsofic exactly when models of one factor carry Lipschitz functions that the other factor must push up; nonsofic actions, if any, accumulate at the trivial action
distinct_from:
  f2xf2-admits-nonsofic-action: that asks whether a nonsofic action exists; this says exactly what a proof of nonsoficity has to provide, and does not provide it.
  mikhailova-left-right-soficity-is-one-color-code: that rewrites soficity of one left-right action as a coloring condition on almost commuting permutations; this treats every p.m.p. action and replaces almost commuting permutations by models of a single free group.
---

Let `F` be free on `a_1,...,a_k` and `F'` free on `b_1,...,b_m`, `G = F x F'`. Let `(Y,d)` be a compact metric space of diameter at most 1 with a continuous action of `G` and an invariant probability measure `mu`. Every p.m.p. action of `G` on a standard probability space has such a model.

For `n >= 1` let `M_n = Sym(n)^m x Y^n`. A point `x = (s_1,...,s_m; f)` is an action of `F'` on `{1,...,n}` with a labelling `f` by points of `Y`. Put

`def(x) = sum_j (1/n) sum_v d(f(s_j v), b_j f(v)) + W(f_* u_n, mu)`,

where `u_n` is the uniform measure and `W` the Wasserstein distance. Let `D(x,x')` be the minimum over `t` in `Sym(n)` of `sum_j d_H(t s_j t^(-1), s'_j) + (1/n) sum_v d(f(v), f'(tv))`, with `d_H` the normalized Hamming distance. `F` acts on `M_n` by `a x = (s; a o f)`.

**Statement.**

1. The action of `G` on `(Y,mu)` is not sofic if and only if there is `c > 0` such that for every `n` there are functions `phi_1,...,phi_k` on `M_n`, 1-Lipschitz for `D`, with

   `sum_i (phi_i(a_i x) - phi_i(x)) + def(x) >= c` for all `x` in `M_n`.

2. Such functions cannot be read off continuously from statistics of a fixed radius. For `R >= 1` let `L_R(x)` be the distribution, for uniform `v`, of the rooted labelled induced ball of radius `R` around `v` in the Schreier graph of `F'`. Let `phi_(i,n) = Phi_(i,n)(L_R(x))` with `R` fixed and the functions `Phi_(i,n)` uniformly equicontinuous for a metric of the weak topology on the probability measures on the compact space of labelled `R`-balls. Then no `c > 0` works for all `n`.

3. If `G` has a nonsofic action, then every weak neighborhood of the trivial action of `G` on a standard atomless space contains a nonsofic action. So all actions of `G` are sofic if and only if all actions in some weak neighborhood of the trivial action are.

**What it means.** A certificate of nonsoficity for two commuting free group actions speaks only about finite models of ONE free group action and about relabelling them by automorphisms that commute with it. Item 2 excludes functions that depend continuously, with one modulus for all `n`, on statistics of one fixed radius. Natural candidates that it does not exclude are global features of the models, such as expansion or the best value of a further coloring. By item 3, being weakly close to the trivial action does not make soficity easier: a proof for all actions in one weak neighborhood of the trivial action would give it for all actions.

**Credit.** The method is close to Paunescu's convex structure on sofic embeddings, https://arxiv.org/abs/1112.2195, and to the use of measures on model spaces by Austin, https://arxiv.org/abs/1510.02392, and Alpeev, https://arxiv.org/abs/1706.01864. A limited search found none of the three items in print; Lemma 2 of the proof and item 3 are short and may be folklore.

**What does not follow.** No such functions are known for any action. Whether `F_2 x F_2` has a nonsofic action stays open.
