---
rg: 2
id: perfect-groups-cannot-be-deformed-from-trivial
kind: claim
title: "A norm-continuous path of representations, or of near-representations, that starts trivially on a perfect normal subgroup stays trivial there; so homotopy can't show that Thompson's F, T or V is MF"
---

**Proved by hand by an AI agent; a second AI agent has read the proof and found it correct. No human expert has read it.** Proof: `perfect-groups-cannot-be-deformed-from-trivial-proof`. The estimate behind it (commutators of elements near 1 are much nearer to 1) is classical. We have not searched for the statement itself.

**Theorem.** Let `G` be a group and `N` a perfect normal subgroup that is the normal closure in `G` of a finite set `Y`. (For instance `N = G` finitely generated and perfect.)
1. There is `d > 0` such that every unitary representation `pi` of `G`, on any Hilbert space, with `||pi(y) - 1|| < d` for all `y` in `Y` is trivial on `N`.
2. Let `pi_t`, `0 <= t <= 1`, be unitary representations of `G` such that `t -> pi_t(y)` is norm continuous for each `y` in `Y`. If `pi_0` is trivial on `N`, all `pi_t` are.
3. Let `G` be finitely presented, and fix a word for each `y` in `Y`. There are `d, C > 0` such that each tuple `U` of unitary matrices with relator defect `D < d` has `max ||y(U) - 1|| <= C D` or `max ||y(U) - 1|| >= d`. So a continuous path of tuples with defect below a constant can't lead from one that is nearly trivial on `Y` to one that isn't.

**Thompson's groups.** For `T` and `V` take `N = G`: they are finitely presented and simple. For `F` take `N = F'`: it is simple and not abelian, so perfect, and any element of it other than 1 generates it as a normal subgroup.

**What it closes.** Voiculescu proved that quasidiagonality is a homotopy invariant (Duke Math. J. 62, 1991). In the form that one would like to use: if `pi_t` is a norm-continuous path of representations and the C*-algebra of `pi_0` is quasidiagonal, then so is the one of the whole path. For a free group one starts at the trivial representation, and all its representations are reached. Suppose one wants to show in this way that `F`, `T` or `V` is MF. Either `pi_0` is trivial on `N`, and then so is the end, by part 2. Or `pi_0` isn't trivial on `N` and its C*-algebra is quasidiagonal. Then `pi_0` is faithful already, because every normal subgroup of these groups other than 1 contains `N`, and the group is MF without any path.

**It also closes a way of repairing finite models.** The finite models of `F` and `V` in arXiv:2610.25415 are exact except near a small set of bad states. One could try to let the model fade out, on the way to the bad states, into a representation that is trivial on `N`. Part 3 forbids this. What is put at the bad end must itself be a model that isn't nearly trivial on `N`.

**What it doesn't say.** Nothing against these groups being MF.
