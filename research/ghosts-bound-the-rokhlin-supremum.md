---
rg: 2
id: ghosts-bound-the-rokhlin-supremum
kind: claim
title: If a Bernoulli shift over G absorbs a direct factor of a Bernoulli shift that is not a point, then the Rokhlin entropies of free ergodic actions of G are bounded or infinite, with an explicit bound
distinct_from:
  strict-automaton-bounds-rokhlin-supremum: that gets a bound from an injective non-surjective automaton, a topological object; this gets one from any measurable absorption, and the bound is twice the entropy of the absorbing shift.
  bernoulli-isomorphism-collapse-set-is-a-subgroup: its item 6 bounds the supremum when two Bernoulli shifts of different entropy are isomorphic; here the absorbed piece need not be Bernoulli.
  seward-per-group-rokhlin-entropy-of-bernoulli-shifts: that is Seward's formula used in the proof.
---
**ESTABLISHED** by [[ghosts-bound-the-rokhlin-supremum-proof]].

`G` is countably infinite, `B_h` is the Bernoulli shift of base entropy `h`, and `s(G)` is the supremum of the finite Rokhlin entropies of free ergodic p.m.p. actions of `G` (Seward).

**Theorem.** Let `X` be an action that is not a point, with `X x B_h = B_h` and `X x Y = B_t` for some action `Y` and finite `h, t`. Then `s(G) <= h + t`. One may take `Y = B_h`, so `s(G) <= 2h`.

**Consequences.**
- If `s(G)` is infinite, then `G` has no ghosts, and an additive entropy with `v(B_h) = h` exists (`bernoulli-entropy-or-paradox`). This holds for all sofic groups.
- If `ST = 1` and `TS != 1` in `M_n(F[G])` for a finite field `F`, then `s(G)` is finite. The theorem gives `2n log|F|`; Seward's own argument (Corollary 4.1 with Theorem 1.10 of
  https://arxiv.org/abs/1501.03367) gives the better bound `s(G) < n log|F|`. What is new here is the case of absorbed actions that do not come from a one-sided inverse or an automaton.
- With the threshold `h_0(G)` of `bernoulli-entropy-or-paradox`: `s(G) <= 2 h_0(G)`.

**Open.** The converse: if `G` has no ghosts, is `s(G)` infinite?

**Credit.** Most of the proof is B. Seward's. Rokhlin entropy, its subadditivity and the formula for Bernoulli shifts are from https://arxiv.org/abs/1405.3604 and https://arxiv.org/abs/1501.03367. The code in the second half of the
proof is the one of Theorem 3.3 and Corollary 3.4 in the second paper, with the same partition; Seward uses it in Corollary 4.2 to show that the Bernoulli shift has relative entropy below `h` over every nontrivial factor. With that
corollary in place of our second half the coin `B_c` is not needed and the inequality is strict, `s(G) < h + t`. The step added here is the lower bound that an absorption gives. A bound for groups with a strict automaton is in
`strict-automaton-bounds-rokhlin-supremum`.

**Status.** The proof was written by an AI and redone by two others, also AI. No human has checked it.
