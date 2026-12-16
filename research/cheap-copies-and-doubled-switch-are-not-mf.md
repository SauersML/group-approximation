---
rg: 2
id: cheap-copies-and-doubled-switch-are-not-mf
kind: claim
title: "Cheap copies of a finitely generated group inside itself, switches whose commutator with a check is an element c that commutes with all of them, and a letter that doubles c exclude MF; no exchange of inside and outside is needed"
distinct_from:
  nonhyperlinear-by-copies-of-a-perfect-group: "That is about average errors and needs an element sigma that exchanges the copied group with a commuting copy. This is about the operator norm and needs no such element, so it can apply to bi-orderable groups."
  doubled-central-element-norm-to-average-models: "That reduces the operator norm to average errors. This counts dimensions directly and uses no theorem on average errors."
---

**Theorem.** Let `G` be a countable group, `A <= G` a finitely generated subgroup, `P` a group with `A <= [P,P]`, and `N` an infinite set ("rooms"). Let `d_oo` and `d_k` (`k in N`) be homomorphisms `P -> A`; write `a_k = d_k(a)` for `a in A`, and `A_k = d_k(A)`. Let `c, t in G`, `z in A`, and `g_k, x_k in G` for `k in N`. Suppose:

- (C1) *Copies.* `d_j(P)` commutes elementwise with `d_k(P)` for `j != k`, and `d_oo(b) d_k(b)^-1` commutes with `d_k(P)` for all `b in P`, `k in N`.
- (C2) *Zooms.* `g_k a g_k^-1 = a_k` for all `a in A`, `k in N`.
- (C3) *Switches.* `x_k` commutes with `A_j` for `j != k`, and `z_k x_k = c x_k z_k`; and `c` commutes with `A`, all `g_k` and all `x_k`.
- (C4) *Doubling.* `t` commutes with `A`, and `t c t^-1 = c^2`.

Then `||c^ - 1|| -> 0` for all unitary matrices `g^` with `||g^ h^ - (gh)^|| -> 0` for all `g, h in G`. In particular, if `c != 1`, then `G` is not MF.

**In words.** `A` works in a hotel, `a_k` is the copy of `a` in room `k`, and `d_oo(a)` does in every room what `a` does. The element `g_k` shrinks the hotel to its room `k`. A switch in room `k` is not felt by the other rooms.

**What is new.** The proofs for average errors compare the inside of the hotel with the outside, by an element `sigma` that exchanges them. In a bi-orderable group such an exchange is impossible: if `sigma^2` commutes with `a`, so does `sigma`. Counting dimensions needs only the zooms `g_k`. As `c` may have infinite order, one cannot cut at an eigenvalue of `c^`. Instead we count only matrices that live where `c^` is far from 1. Two switches multiply their number by almost 3, if "far" may become a little less far; and the letter `t` says that this weaker condition at most doubles it.

**Finite order.** If `c` has finite order and commutes with `A`, all `g_k` and all `x_k`, then (C4) is not needed; see the last section of the proof.

**Limits.** There is no version for average errors: the group of `bi-orderable-group-that-is-not-mf` satisfies (C1)-(C4) with `c != 1`, and it is sofic. So for average errors the exchange `sigma`, or something in its place, is really needed.

**Use.** `bi-orderable-group-that-is-not-mf`.

**Status.** Proved by hand by an AI agent and read line by line by one fresh AI agent (verdict: correct; small repairs made). No human expert, not formalized.
