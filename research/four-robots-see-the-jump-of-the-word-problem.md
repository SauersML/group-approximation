---
rg: 2
id: four-robots-see-the-jump-of-the-word-problem
kind: claim
title: "To foretell whether teams of robots stop is as hard as the word problem on a torsion group, and as hard as the Turing jump of the word problem, from four robots on, on every other finitely generated group; on Z x K with K a torsion group three robots reach the jump exactly if the word problem of K is generalised low"
---

This page completes [fate-of-robot-teams-on-groups](fate-of-robot-teams-on-groups.md) for groups whose word problem no program can solve. The rules for the robots are the same.

**Notation.** `G` is a finitely generated group, `WP(G)` is the set of words in the generators that are trivial in `G`, and `Stop_k(G)` is the set of all programs of teams of `k` robots that stop on `G`. For sets `A, B` of words or numbers, `A ≤_T B` means that a program can decide `A` if it may ask questions about `B`, and `A ≡_T B` means both `A ≤_T B` and `B ≤_T A`. `A ⊕ B` is the set that contains the information of both. `A'`, the *jump* of `A`, is the halting problem for programs that may ask questions about `A`; it is always strictly harder than `A`. In particular `0'` is the ordinary halting problem.

**Theorem.** Let `G` be a finitely generated group.

1. *Torsion groups.* If every element of `G` has finite order, then `Stop_k(G) ≡_T WP(G)` for all `k ≥ 2`.
2. *All other groups.* If `G` has an element of infinite order, then `Stop_k(G) ≡_T WP(G)'` for all `k ≥ 4`.
3. *Three robots.* If `G` has an element of infinite order, then `WP(G) ⊕ 0' ≤_T Stop_3(G) ≤_T WP(G)'`. If `G = H × K` with a finitely generated torsion group `K` and a finitely generated group `H` that has an element of infinite order, then `Stop_3(G) ≤_T WP(K) ⊕ WP(H)'`. So if the word problem of `H` is solvable, for example if `H = Z`, then `Stop_3(G) ≡_T WP(K) ⊕ 0'`.
4. *Every degree occurs.* For every set `X` of natural numbers there is a finitely generated torsion group `K_X` with `WP(K_X) ≡_T X`.
5. *Two robots can be enough.* For every set `X` of natural numbers there is a solvable group `G_X` with two generators such that `WP(G_X) ≡_T X` and `Stop_2(G_X) ≡_T X'`.

**In words.** Give somebody the full multiplication table of the group. If every element has finite order, the fate of all teams can be read off. If not, then four robots can hide something that is exactly one jump beyond the table. With four or more robots there is nothing in between: a group is a torsion group if and only if the fate of all its robot teams is not harder than its word problem.

**When is the fourth robot needed?** The fourth robot waits at the starting place. So the team can walk along a word `w` that it has just calculated, and see whether it is back: it asks whether `w = 1`. On some groups it is not needed: on `G_X` already two robots reach the jump. By 3 and 4, on `Z × K_X` three robots reach `X ⊕ 0'` and four reach `X'`.

- For `X = 0'` four robots are stronger than three: `X ⊕ 0' ≡_T 0'`, and `X' = 0''`.
- There are sets `X` that no program can decide and that have `X' ≡_T 0'`, the *low* sets that are not computable (Jockusch and Soare). For these, three robots are as strong as four, although the word problem of `Z × K_X` is unsolvable.

In general, on `Z × K` three robots are as strong as four exactly if `WP(K)' ≡_T WP(K) ⊕ 0'`; sets with this property are called *generalised low*. If the word problem of `G` is solvable, three robots are always enough, by 2 and 3.

**What is known.** The main ideas are due to V. Salo and I. Törmä. They study what teams of finite automata ("heads") on a group can recognise when every place of the group carries a colour; the sets of colourings that `k` heads can define form a class `S(G,k)`.

- That the fourth head answers questions `w = 1` is in the proof of their Theorem 2 (*Independent finite automata on Cayley graphs*, Nat. Comput. 16 (2017)): for groups with an element of infinite order, `S(G,4)` is the largest class, and it is given by programs with questions about the word problem. Part 2 is the same argument without colours.
- That three heads on `Z × K` with `K` a torsion group stay close to each other in the direction of `K` is the idea of their Proposition 2, and of Salo, *Four heads are better than three* (arXiv:2003.05706), who proved that `S(G,3) ≠ S(G,4)` for some groups. For part 3 a simpler argument is enough, because there are no colours.
- Salo's Theorem 1 says that every recursively enumerable set is Turing equivalent to the word problem of some finitely generated torsion group, even one of bounded exponent. Part 4 is for all sets, not only for these, and the construction is different: it is the trick of P. Hall (many central elements, marked by orbits of pairs) over Grigorchuk's group.
- Salo conjectures (Conjecture 1 of the same paper) that for groups with an element of infinite order the classes `S(G,k)` grow up to `k = 4` exactly if the word problem is unsolvable. In our question, about uncoloured groups and up to Turing equivalence, the border is another one: on the groups `Z × K` it is "generalised low", and on the groups `G_X` two robots are always enough. This does not contradict the conjecture, because the two questions are different.

We found no earlier statement about the degree of the stopping problem (search of 2026-12-16, as on the page above).

**Between the two bounds.** Both bounds for three robots in part 3 are attained, for every degree of the word problem: the lower one by `Z × K_X`, the upper one by `G_X`. And `Stop_3(G)` can also lie strictly between them: for `G = G_X × K_Y` it is `X' ⊕ Y` up to Turing equivalence, while the bounds are `X ⊕ Y ⊕ 0'` and `(X ⊕ Y)'`; section 7 of the proof has an example in which these three are different.

**Open.** For which groups are three robots as strong as four? Is there an answer in terms of the group, for example of its subgroups and of the orders of its elements?

**Credit.** The group `G_X`, part 5, and the step from `Z × K` to `H × K` in part 3 are due to the AI reader who checked these pages.
