---
rg: 2
id: uniform-lifts-over-s-integers-avoid-the-primes-in-s
kind: claim
title: In sofic approximations of Kazhdan groups over rings of S-integers, whole root groups have uniform lifts, and these are trivial on an ideal prime to S (given Section 2 of Thom's preprint)
distinct_from:
  thom-uniform-lifts-along-kazhdan-subgroups: that gives lifts of finitely generated central subgroups; root groups over a ring of S-integers are not finitely generated, and this treats them.
---

**Setting.** `K` is a number field with ring of integers `O`, `S` a finite nonempty set of finite places, `O_S` the ring of `S`-integers, and `K_v` the completion at `v`. An ideal of `O` is *prime to S* if no prime in `S` divides it. `q >= 1` is an integer and `V = (q O_S)^r`. The words *lift*, *flexible enlargement*, and the facts (a) to (d) are those of `thom-uniform-lifts-along-kazhdan-subgroups`.

Let `Lambda` be a finitely generated group with a sofic approximation `rho_n` on finite sets `X_n`, `P` an infinite subgroup with property (T), and `y : V -> Z(P)` an injective homomorphism into the centre of `P`. A *good lift* of `(P,V)` is a sequence of actions `T_n : V -> Sym(X_n^+)` on flexible enlargements such that

- `d(T_n(u), rho_n(y(u))) -> 0` for every `u in V`;
- `sup_(u in V) d([T_n(u), rho_n(p)], 1) -> 0` for every `p in P`;
- `T_n` is trivial on `a_n V` for some nonzero ideal `a_n` of `O` prime to `S`.

**Statement** (given `thom-uniform-lifts-along-kazhdan-subgroups`).

1. *Existence.* Suppose that `Y` is a set of elements of `Lambda` that normalize `P`, and that for every `s in Y` there is `g_s in GL_r(O_S)` with `s y(u) s^(-1) = y(g_s u)` for `u in V`. Suppose that for every `v in S` no Borel probability measure on the projective space of `K_v^r` is invariant under all transposed matrices `g_s^T`, `s in Y`. Then `(P,V)` has a good lift along every sofic approximation of `Lambda`.
2. *Uniqueness.* Fact (d) holds for good lifts, with the supremum over all of `V`.
3. *Inheritance.* Let `V` be the direct sum of `V_1, ..., V_k`, where each `V_i` is spanned by some of the coordinates. Suppose that for each `i` there is a pair `(P_i, V'_i)` with a good lift, with an injective homomorphism `y_i : V'_i -> Z(P_i)`, and an `O_S`-linear map `j_i : V_i -> V'_i` with `y = y_i j_i` on `V_i`, such that some infinite Kazhdan group contains `y(V_i)` and is contained in `P` and in `P_i`. Then `(P,V)` has a good lift.

**When the condition in item 1 holds.** Let `N >= 1`. It holds for `r = 2` if the `g_s` include all matrices `[1,c;0,1]` and `[1,0;c,1]` with `c in N O_S`. It holds for `r = 3` if the `g_s` include the actions of these matrices on symmetric tensors of degree 2, in any `O_S`-basis.

**In words.** Finite quotients of a group such as `SL(d,O_S)`, `d >= 3`, see only the primes outside `S`. The claim says that every sofic approximation has the same property, for the root groups to which it applies.

**What the hypothesis on projective space does.** The proof splits a lift into a part that is trivial on an ideal prime to `S` and a part that is trivial on an ideal divisible only by primes in `S`, and shows with this hypothesis that the second part is trivial at almost every point. Without the hypothesis this argument fails. For `V = Z[1/p]` with multiplication by `p` the projective space is a point, and the solvable group `Z[1/p] x| Z` has sofic approximations in which `Z` acts through finite `p`-groups and moves almost all points. That group does not have property (T), so this is not a counterexample to item 1 without the hypothesis; we do not know one.

**Trust.** Everything rests on Section 2 of Thom, https://arxiv.org/abs/2612.24298 (15 December 2026, not refereed). The rest is elementary.
