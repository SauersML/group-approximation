---
rg: 2
id: gem-one-sided-inverses-mod-p-and-bounded-width
kind: claim
title: A given pattern of coincidences that makes ab = 1 over F_p forces ba = 1 in every weakly sofic group exactly if, in all finite groups, some list of coincidences giving ba = 1 costs a bounded number of broken rules
distinct_from:
  gem-every-distance-inequality-is-bounded-width: "There the conclusion is one word. Here it is a choice between finitely many lists of words, because ba = 1 can come true in several ways."
  strict-reverse-words-lie-in-bounded-width-profinite-closures: "That is the open statement that a bound exists for all automata over finite alphabets. This is an equivalence for one given pair of matrices over F_p, and it asserts no bound."
  weakly-sofic-group-algebras-are-stably-finite: "That is the open statement that ba = 1 always follows for weakly sofic groups. This turns each single case of it into a statement about finite groups."
---
**Status.** Proved, see the route `gem-one-sided-inverses-mod-p-and-bounded-width-proof`. AI proof, read line by line by a second AI agent and in outline by a third one; no error found. No human expert has read it. No search for earlier work is recorded, so nothing is said about novelty.

## Statement

Fix a prime `p`, a number `n`, finite sets `I`, `J`, and `n x n` matrices `A_i`, `B_j` over `F_p`. For elements `g_i`, `h_j` of a group `K` (the *constants*) put
`a = sum_i A_i g_i` and `b = sum_j B_j h_j` in the ring of `n x n` matrices over `F_p[K]`.

- *Rules.* Fix an equivalence relation `E` on `(I x J)` with one extra point `*`, such that the sum of `A_i B_j` over the class of `*` is `1` and over every other class is `0`. The rules are the
  words `g_i h_j (g_i' h_j')^-1` for `(i,j) ~ (i',j')` and `g_i h_j` for `(i,j) ~ *`, and finitely many further words in the constants, chosen at will. If all rules are `1`, then `ab = 1`.
- *Lists.* Let `D_1, ..., D_s` be ALL equivalence relations on `(J x I)` with an extra point `*` for which the sum of `B_j A_i` over the class of `*` is `1` and over every other class is `0`. Each gives
  a list `P_t` of words in the same way. Then `ba = 1` exactly if for some `t` all words of `P_t` are `1`.
- *Bundles.* For constants in a finite group `H` let `B_C` be the set of products of at most `C` conjugates in `H` of the rules and their inverses.

**Theorem.** The following are equivalent.

1. There is a number `C` such that for every finite group and every choice of constants in it, some list `P_t` lies entirely in `B_C`.
2. For every weakly sofic group and all constants in it that satisfy the rules, `ba = 1`.

**Corollary.** If 1 holds, and `K` has constants that satisfy the rules with `ba != 1`, then `K` is not weakly sofic.

**Corollary.** `weakly-sofic-group-algebras-are-stably-finite` holds exactly if 1 holds for all `p`, `n`, `A_i`, `B_j` and `E`.

## What it is for

Groups with `ab = 1` and `ba != 1` over `F_p` exist for every `p` (`direct-finiteness-fails-in-every-positive-char`, a preprint). So a bound as in 1 for the rules of one such pair would prove
`non-weakly-sofic-group-exists`. One may add any finite set of relations of `K` to the rules: this makes `B_C` larger and the bound easier. If no bound exists for any finite set of relations of `K`, this does not say that `K`
is weakly sofic. It gives other weakly sofic groups with such a pair.

## Attempts

- **Ranks in characteristic `p`, and permutations.** They show that `K` has no imitation by matrices over a field of characteristic `p` with the rank distance
  (`linear-sofic-group-algebra-is-stably-finite`), and none by permutations. They give no bound for other distances.
- **Where nothing is known to us:** the groups `PSL_N(q)` with `N` large and `q` prime to `p`. There a broken rule can have small rank while no rank over a field of characteristic `p` sees it. No argument was
  found, and this case was not pursued further.
