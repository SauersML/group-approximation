---
rg: 2
id: herzog-schoenheim-solvable-quotient-criterion-proof
kind: route
title: Weigh the part of the quotient on which the partition is not made of whole cosets of N
target: herzog-schoenheim-solvable-quotient-criterion
requires: [coset-union-bound-characterizes-solvable-groups]
---
For a finite set `A` of positive integers let `dens(A)` be the density of the integers divisible by some element of `A`.

**(a)** *If `A` is a nonempty finite set of positive integers all of whose prime factors lie in a finite nonempty set `P` of primes, then `Σ_{a in A} 1/a < Π_P · dens(A)`, where `Π_P = ∏_{p in P} p/(p-1)`.* For a random integer `n` the `P`-part `n_P` equals a given `P`-number `a` with probability `∏_{p in P} p^{-v_p(a)}(1-1/p) = 1/(aΠ_P)`. If `n_P in A` then some element of `A` divides `n`. So `Σ_{a in A} 1/a <= Π_P dens(A)`. Take `a` the largest element of `A` and `p in P`: the event `n_P = ap` has positive probability, `ap` is not in `A`, and `a | n`. So the inequality is strict.

**(b)** *`dens({h_il_i}) <= dens({h_i}) · dens({l_i})` for finitely many pairs.* By the splitting lemma in the proof of [[coset-union-bound-characterizes-solvable-groups]], the left side is at most the probability that `h_i | s` and `l_i | t` for some `i`, with `s`, `t` independent and uniform modulo a common multiple. That event implies that some `h_i` divides `s` and some `l_j` divides `t`.

**The proof.** Let `G = ⊔ g_iH_i`, `i in I`, be a distinct-index partition. Put `h_i = [G:H_iN]` and `l_i = [N : H_i ∩ N]`, so `[G:H_i] = h_il_i`, and let `Y_i` be the image of `g_iH_i` in `Q = G/N`, a left coset of a subgroup of index `h_i`. Let `V = {i : l_i > 1}`; this is the set of `i` for which `H_i` does not contain `N`. Suppose `V` is not empty. Let `Y = ∪_{i in V} Y_i`.

If `j` is not in `V`, then `g_jH_j` is a union of cosets of `N`, the full preimage of `Y_j`. So `Y_j` is disjoint from `Y_i` for every `i != j`, because the pieces are disjoint. As the pieces cover `G`, the set `Q` is the disjoint union of `Y` and the `Y_j`, `j not in V`. Therefore, with `μ` the uniform measure on `Q`,

`μ(Y) = 1 - Σ_{j not in V} 1/h_j = 1 - Σ_{j not in V} 1/[G:H_j] = Σ_{i in V} 1/(h_il_i)`.

The numbers `h_il_i`, `i in V`, are pairwise different, and their prime factors divide `|G|`. By (a), (b), and the union bound in the solvable group `Q`, applied to the cosets `Y_i`, `i in V`,

`μ(Y) < Π(G) · dens({h_il_i}_{V}) <= Π(G) · dens({h_i}_V) · dens({l_i}_V) <= Π(G) · μ(Y) · δ(N)`,

where the last step also uses that each `l_i`, `i in V`, is the index of a proper subgroup of `N`. Since `μ(Y) > 0`, this gives `Π(G)δ(N) > 1`, against the hypothesis. So `V` is empty and every `H_i` contains `N`.

Then the images `Y_i` partition `G/N` into at least two cosets of subgroups with the same pairwise different indices, which is impossible if `G/N` satisfies the conjecture. ∎
