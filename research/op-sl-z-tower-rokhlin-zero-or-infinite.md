---
rg: 2
id: op-sl-z-tower-rokhlin-zero-or-infinite
kind: claim
title: For the compatible non-residually-finite extensions E_d of finite-index subgroups of SL(d,Z) constructed in op-sl-z-compatible-persistent-extensions, either every E_d with d >= 3 is Rokhlin-maximal, or their Rokhlin suprema tend to zero and every free ergodic action of the union has zero Rokhlin entropy
distinct_from:
  op-deligne-tower-rokhlin-zero-or-infinite: that is the same alternative for Deligne's extensions of Sp(2g,Z), whose extensions of order at least 3 are not sofic in genus at least 5, given a preprint; this is for SL(d,Z), where we know of no proved result about soficity for d = 3, 4, 5.
  sl3z-nonsofic-action-or-fp-sofic-non-rf-kazhdan: that is an alternative about soficity, for one extension at a time; this is an alternative about Rokhlin entropy, for the whole family at once.
  op-sl-z-compatible-persistent-extensions: that constructs the family; this is about its Rokhlin entropy.
  rokhlin-supremum-dichotomy-with-centralized-self-copies: that is the general vanishing theorem for unbounded commuting finite subgroups; this applies the idea to a tower and adds a rate.
  rokhlin-maximality-ascends-finite-normal-extensions: that is the open question whether finite extensions of maximal groups are maximal; this shows what a failure for one of these extensions would force, and proves neither side.
---

**Setting.** `h_sup(G)` is the supremum of the finite Rokhlin entropies of free ergodic p.m.p. actions of a countably infinite group `G`; `G` is *Rokhlin-maximal*
if `h_sup(G) = ∞`. Let `p` be an odd prime, and let `E_3 < E_4 < ...` be a family with the properties in the statement of `op-sl-z-compatible-persistent-extensions`, including its item 3: `E_d` is a central
extension of a finite-index subgroup `Lambda_d` of `SL(d,Z)` by a finite cyclic `p`-group `A`, and it is not residually finite. Let `E_∞` be the union of the
`E_d`. It is a central extension by `A` of the union of the `Lambda_d`, which is a sofic group.

**Statement.**

1. `h_sup(E_(a+b)) <= 2^(1-b) h_sup(E_a)` for all `a >= 3` and `b >= 1`.
2. The following are equivalent.
   - (a) `E_d` is Rokhlin-maximal for every `d >= 3`.
   - (b) `E_∞` is Rokhlin-maximal.
   - (c) Some free ergodic p.m.p. action of `E_∞` has positive Rokhlin entropy.
3. If they fail, then `h_sup(E_∞) = 0`, and `h_sup(E_d)` tends to `0` exponentially in `d`.

**What it says for d = 3, 4, 5.** One free ergodic action of `E_∞` with positive Rokhlin entropy would show that `E_3`, `E_4` and `E_5` are Rokhlin-maximal. In the other
direction, if one of these three groups is not Rokhlin-maximal, then every free ergodic action of `E_∞` has zero Rokhlin entropy. A sofic group is Rokhlin-maximal, so
in that case the group is not sofic. The proof uses no preprint about soficity.

**What does not follow.** Neither side of the alternative is proved. The theorem does not decide whether `E_3`, `E_4` or `E_5` is sofic, and it gives no upper bound for
`h_sup(E_3)`. For `d >= 6` no `E_d` is sofic if Section 2 of Thom's unrefereed preprint https://arxiv.org/abs/2612.24298 is right
(`finite-by-sl6z-lattice-sofic-iff-rf`), so soficity cannot then prove (a). For what that preprint announces for `d >= 4`, see
`op-sl-z-compatible-persistent-extensions`.

**Credit.** The step from commuting finite subgroups to small entropy is Seward's (Theorem 1.11 of https://arxiv.org/abs/1501.03367). The idea of using `SL(d,Z)` is due to
agent ga-open. No priority is claimed.
