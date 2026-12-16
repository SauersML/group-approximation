---
rg: 2
id: least-shift-entropy-reduces-to-simple-groups
kind: claim
title: The least entropy e(A) of the shift in free actions of A wr Z satisfies max(e(R), e(A/R)) <= e(A) <= e(R) + e(A/R) for every normal subgroup R, so whether it is 0 is decided by the composition factors; for Alt(5) names in {1,...,5} are enough, and e(Alt(5)) < 1.36
distinct_from:
  the-least-entropy-of-the-shift-of-a-hotel: that defines e(A), shows that it is the least entropy and that it is 0 for solvable groups; this reduces the open case to simple groups and to smaller sets of names.
---

**Does entropy see solvability?** The number `e(A)` of a finite group `A` is the least entropy of the shift `t` in essentially free measure preserving actions of `A wr Z`. It is 0 if `A` is solvable (`the-least-entropy-of-the-shift-of-a-hotel`).
Is it positive for all other finite groups? This page reduces the question to minimal simple groups, that is, non-abelian finite simple groups in which every proper subgroup is solvable, such as `Alt(5)`.

**Names in cosets.** Let `B` be a subgroup of `A`, and let `A/B` be the set of cosets `a B`. A *system of names in* `A/B` for `n` rooms is a map `v = (v_1, ..., v_n)` from `A^n` to `(A/B)^n` such that for every `p` and every `h` in `A`: if `b_p` is replaced by `h b_p` and the other coordinates stay the same, then `v_p` is replaced by `h v_p`.
Let `e(A; A/B)` be the infimum of `H(v)/n` over all `n` and all such systems, where `H(v)` is the Shannon entropy of `v(b)` for a uniformly random `b` in `A^n`. So `e(A) = e(A; A/1)`.

**Theorem.** Let `A` be a finite group.

1. For every subgroup `B`: `e(A; A/B) <= e(A) <= e(A; A/B) + e(B)`. So `e(A) = e(A; A/B)` if `B` is solvable.
2. For every normal subgroup `R`: `e(A; A/R) = e(A/R)`, and `max(e(R), e(A/R)) <= e(A) <= e(R) + e(A/R)`.
3. `e(A) = 0` if and only if `e(C) = 0` for every composition factor `C` of `A`. The finite groups with `e(A) = 0` are closed under subgroups, quotients and extensions.
4. `e(A) > 0` holds for all finite groups `A` that are not solvable if and only if it holds for all minimal simple groups.
5. `e(Alt(5)) = e(Alt(5); {1, ..., 5}) <= (log 5)/10 + (2 log 20)/5 < 1.36`.

**The puzzle for Alt(5).** There are `n` players. Player `p` has a uniformly random permutation `b_p` in `Alt(5)`, independent of the others, which all others can see. The others choose a point `u_p` in `{1, ..., 5}`, by a rule that depends on all permutations except `b_p`. The name of player `p` is `b_p(u_p)`. Each single name is uniformly distributed, whatever the rules are.
How small can the entropy of the list of all names be, per player? By part 5 the infimum over all `n` and all rules is `e(Alt(5))`. We do not know whether it is 0.

For comparison: if the players have elements of a finite solvable group, acting on any non-empty finite set, then the infimum is 0.

**Attribution.** Part 1 for subgroups that are not normal, the bound in part 5 and the reduction to simple groups are due to `ref-15`, the referee of `the-least-entropy-of-the-shift-of-a-hotel`.

Proof in `names-in-cosets-fit-together`.
