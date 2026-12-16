---
rg: 2
id: the-least-entropy-of-the-shift-of-a-hotel
kind: claim
title: For a finite group A, the least entropy of the shift t in essentially free measure preserving actions of A wr Z is a number e(A) given by a finite puzzle; almost every action attains it, in the sense of Baire category, and it is 0 if A is solvable
distinct_from:
  the-shift-of-a-hotel-generates-a-discrete-subgroup: that shows that the powers of t cannot come back to the identity; this shows that t can nevertheless have entropy 0.
  a-hotel-with-an-invariant-measure-needs-fast-orbits: that bounds the growth of orbits of the whole group from below; this is about the entropy of the single element t.
---

**Does entropy see solvability?** In `A wr Z` the generator `t` of `Z` moves infinitely many commuting copies of `A`. How little entropy can `t` have in a free measure preserving action? If `A` is finite and solvable, the answer is 0. For other finite groups we do not know.

**The puzzle.** Let `A` be a finite group and `n >= 1`. A *system of names* for `n` rooms is a map `v = (v_1, ..., v_n)` from `A^n` to `A^n` such that for every `p`, every
`b` in `A^n` and every `h` in `A`: if `b_p` is replaced by `h b_p` and the other coordinates stay the same, then `v_p` is replaced by `h v_p`. Nothing is asked about how the other names change. For example, `v(b) = b`
is a system of names. Let `H(v)` be the Shannon entropy of `v(b)` for a uniformly random `b` in `A^n`, and

    e(A) = infimum of H(v)/n over all n and all systems of names for n rooms.

So `e(A)` measures how much information per room is needed, if each name only has to follow its own guest.

Let `W = A wr Z`, and let `t` be the generator of `Z`. All actions are measure preserving, on standard probability spaces. The set of actions of `W` on a fixed space without atoms, with the weak topology, is a Polish space.

**Theorem 1.** Let `A` be a finite group.

1. If `W` acts and `A` acts essentially freely, then the entropy of `t` is at least `e(A)`.
2. The actions of `W` that are essentially free and in which the entropy of `t` is equal to `e(A)` contain a dense G-delta set.

So `e(A)` is the smallest entropy that `t` can have in an essentially free action, and it is attained.

**Theorem 2.** Let `A` be a finite group.

1. `e(A) <= (log |A|)/2` if `A != 1`.
2. If `B` is a subgroup of `A`, then `e(B) <= e(A)`.
3. If `R` is an abelian normal subgroup of `A`, then `e(A) <= e(A/R)`.
4. If `A` is solvable, then `e(A) = 0`.

**Corollary.** `Sym(3) wr Z` has an essentially free measure preserving action in which `t` has entropy 0. So the shift of a hotel can have entropy 0, although no sequence `t^(k_i)` with `k_i -> oo` tends to the identity
(`the-shift-of-a-hotel-generates-a-discrete-subgroup`).

**Open.** Is `e(A) > 0` for `A = Alt(5)`? By Theorem 2 we know only `0 <= e(Alt(5)) <= (log 60)/2`. If it is positive, then `e(A) > 0` for every `A` that contains `Alt(5)`, by part 2, while `e(A) = 0` for every solvable `A`.

**Attribution.** That the entropy can be 0 for `A = Sym(3)`, with the names for `k^2` rooms, the tilings and the argument by Baire category, was found by the referee `ref-17` of `the-shift-of-a-hotel-generates-a-discrete-subgroup`. The number
`e(A)`, the lower bound and the step for abelian normal subgroups were added afterwards. We searched for a source only for a short time and found none.

Proof in `names-that-follow-only-their-own-guest`.
