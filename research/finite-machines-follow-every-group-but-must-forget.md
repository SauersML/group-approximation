---
rg: 2
id: finite-machines-follow-every-group-but-must-forget
kind: claim
title: "Finite machines that may forget can follow every finitely generated group; the least they must forget per move is a number between 0 and the asymptotic entropy of the random walk, and it is 0 exactly for sofic groups"
distinct_from:
  finite-worlds-fool-nearly-all-or-exponentially-few: "There every move is a permutation and all points count the same, and the question is how many points can be fooled. Here moves may merge points, the points are weighed by the long-run law of a random walk, nearly all of them are fooled for every group, and the question is how much is forgotten. Part 2 of the theorem uses the share of fooled points from there, but only with steps forwards; the lemma at the end of the proof compares the two."
---

**Setting.** `Sigma` is a finite set of letters, each letter `s` stands for an element `[s]` of a group `G`, and every element of `G` is a product of letters (for example: a finite list of generators together with their inverses). `mu` is a probability on `Sigma` with `mu(s) > 0` for all `s`, and `mu_0` is the smallest `mu(s)`. For a word `u = s_1 s_2 ... s_k` (read in time) let `[u] = [s_k] ... [s_1]`. Logarithms are natural.

A *machine* is a finite set `X` with one map `f_s : X -> X` for each letter. The maps need not be one-to-one. Let `f_u = f_(s_k) ... f_(s_1)`. The letters come at random, independently, with the law `mu`. Let `pi` be a *stationary* law of the state: `pi = sum_s mu(s) f_s pi`. Every machine has one.

A state `x` is *fooled up to radius `r`* if for all words `u`, `v` of at most `r` letters: `f_u x = f_v x` exactly if `[u] = [v]`. The machine *follows `G` at level `n`* if `pi(x is fooled up to radius n) >= 1 - 1/n`.

What the machine *forgets per move* is

    E = sum_s mu(s) H(x | f_s x),        x with the law pi,

the uncertainty that is left about the old state when one knows the letter and the new state. Also `E = I(x' ; s)` with `x' = f_s x`: *what is forgotten per move is exactly what the new state tells about the last letter.* It is also `sum_s mu(s) KL(f_s pi || pi)`, the number that is called *Furstenberg entropy* for stationary actions of groups. So `0 <= E <= H(mu)`, and `E = 0` exactly if every `f_s` permutes the states that have `pi(x) > 0`.

Let `F_n(G,mu)` be the infimum of `E` over all machines that follow `G` at level `n`, and `F(G,mu) = sup_n F_n(G,mu)`: *the forgetting rate of `G`.*

Let `h(G,mu) = lim H(x_t)/t` be the asymptotic (Avez) entropy of the random walk `x_t = [s_t] ... [s_1]`. And let `a(r)` be the largest share of points, or the supremum of the shares, that are fooled up to radius `r` in a finite set with one *permutation* for each letter, all points counted equally. `G` is sofic exactly if `a(r) = 1` for all `r`.

**Theorem.**

1. *Forgetting is enough.* Every finitely generated group can be followed at every level, and `F(G,mu) <= h(G,mu)`. More generally `F(G,mu) <= h(G/N,mu)` for every sofic normal subgroup `N`.
2. *Forgetting is needed exactly outside the sofic groups.* If in some machine the share `p` of the states (in the law `pi`) is fooled up to radius `r >= 1`, then

        E/mu_0 + (E/(2 mu_0))^(1/2)  >=  (p - a(r)) / K_r,        K_r = |Sigma| + |Sigma|^2 + ... + |Sigma|^r.

   So `F(G,mu) = 0` exactly if `G` is sofic.

**Small shares.** If `G` is not sofic, `a(r) -> 0` as `r` grows (`finite-worlds-fool-nearly-all-or-exponentially-few`, with the lemma at the end of the proof). So by part 2, for every `p > 0` there are a radius `r` and a number `c > 0` such that every machine in which at least the share `p` of the states is fooled up to radius `r` forgets at least `c` per move.

**What `F` counts.** `F` is also the exponent with which finite worlds with permutations can fool a traveller who walks at random, and it is at most the speed of the walk times the discovery rate: `forgetting-is-the-exponent-of-a-random-traveller`.

**What is not claimed.** The bounds on the two sides are far apart. The first value of `F` for a group that is not sofic is in `delignes-group-forgets-the-entropy-of-the-lagrangians`, and we do not know whether `F = h` can hold for such a group. (For the integers both are 0.)

**What is known around it.** For part 1 the nearest result we found is a theorem of Fraczyk and van Limbeek (*Heat kernels are not uniform expanders*, Ann. H. Lebesgue 7 (2024), [arXiv:1905.13584](https://arxiv.org/abs/1905.13584), Corollary 4.4 of the printed version): every stationary random graph is hyperfinite in a sense that fits stationary laws. Their tool is the amenability of the Poisson boundary; the walk used here is explicit and gives the bound by `h`. The reader of this page remarked that part 1 without the bound by `h` should also follow from two known theorems: the action on the Poisson boundary is amenable (Zimmer), and amenable equivalence relations are hyperfinite (Connes, Feldman and Weiss). We have not written this out. Weak containment for stationary actions, with Furstenberg entropy, is in Burton, Lupini and Tamuz, [arXiv:1603.05013](https://arxiv.org/abs/1603.05013); the values of Furstenberg entropy are studied by Bowen (*Random walks on random coset spaces with applications to Furstenberg entropy*, [arXiv:1008.4933](https://arxiv.org/abs/1008.4933)), by Bowen, Hartman and Tamuz, [arXiv:1210.5897](https://arxiv.org/abs/1210.5897), and Hartman and Yadin, [arXiv:1701.08350](https://arxiv.org/abs/1701.08350). We saw all of these only in excerpts and found no earlier form of the theorem; this is not a claim of priority.
