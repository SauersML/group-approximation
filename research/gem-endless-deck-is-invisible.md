---
rg: 2
id: gem-endless-deck-is-invisible
kind: claim
title: For every kind of finite world, either every countable group can be imitated in it, or every imitation of the group of all permutations of a countable set sends every permutation to 1; for finite permutations and for finite unitary matrices the second case holds
distinct_from:
  gem-one-group-defeats-three-imitations: "That claim asks for some countable group without the three properties. This one is about one well-known uncountable group, and says that nothing of it is seen, not only that something is missed."
  gem-empty-hotel-all-or-nothing: "The same kind of dichotomy for one finitely generated group, where a quotient of the infinite dihedral group may survive. Here nothing survives."
  gem-one-group-defeats-all-imitation: "That claim asks for one countable group and one element that every imitation loses. Its route gem-all-imitations-die-when-two-do puts two bad groups into a simple group obtained from an embedding theorem. Here the common group is Sym(N), and either nothing of it is lost or everything."
---
**Status.** Proved, see the route `gem-endless-deck-is-invisible-proof`. Another AI agent of the project has read the proof line by line and found no gap. No human expert has read it, and it is not in Lean. The input is that some countable group is not MF, not hyperlinear and not sofic. The section "Attempts" was not checked.

## Words
A *world* is a group `K` with a distance `D` that does not change when both elements are multiplied by the same third one, on the left or on the right. An *imitation* of a group `G` is a sequence of maps
`g -> g^` from `G` into worlds, one world for each map, with `D(g^ k^, (gk)^) -> 0` for all `g, k` in `G`. It *sees* `g` if `D(g^, 1)` does not tend to `0`. It is *trivial* if it sees nothing.

A *kind* of world is any class of worlds. Examples: permutations of `N` cards with the share of cards that differ (sofic); unitary `d x d` matrices with the normalized Hilbert-Schmidt distance (hyperlinear) or with the
operator norm (MF); invertible `d x d` matrices over a field with the normalized rank (linear sofic); all finite groups with all such distances (weakly sofic). We say that `G` *can be imitated* in this kind of world if every
`g != 1` in `G` is seen by some imitation of `G`. If a countable group has the property in brackets in its usual form, where one imitation sees all `g != 1` at once, then it can be imitated in this sense.

## Statement
Let `Sym(N)` be the group of all permutations of a countable infinite set.

1. For each kind of world: either every countable group can be imitated, or every imitation of `Sym(N)` is trivial.
2. Every imitation of `Sym(N)` by permutations of finite sets, or by unitary matrices of finite size, with the normalized Hilbert-Schmidt distance or with the operator norm, is trivial.

In words: finite decks and finite matrices see nothing at all of the shuffles of an endless deck.

We do not show that the two cases of 1 exclude each other. `Sym(N)` is not countable and an imitation is a sequence of maps, so even if every countable group can be imitated, it is not clear that `Sym(N)` has an imitation that sees something.

## Proof
**Lemma.** *Let `M` be a normal subgroup of `Sym(N)` that contains an element `g` which moves infinitely many points. Then `M = Sym(N)`.*

This is a part of a classical theorem of Schreier and Ulam (1933). A direct proof: choose points `b_1, b_2, ...` one after the other, each moved by `g` and different from all `b_j`, `g b_j`, `g^(-1) b_j` chosen before, and let
`B` be the set of the `b_i` with even `i`. Then `B` and `gB` are disjoint, and infinitely many points lie outside both. Let `b` be a permutation with `b^2 = 1` that moves exactly the points of `B`. Then `q = b g b^(-1) g^(-1)` lies in `M`.
It acts on `B` as `b`, on `gB` as `g b^(-1) g^(-1)`, and nowhere else. So `q^2 = 1`, and `q` moves infinitely many points and leaves infinitely many alone. Call such permutations *good involutions*. Any two of them are conjugate, so all of
them lie in `M`.

Let `t` be any permutation with `t^2 = 1`. If `t` leaves infinitely many points alone, split these into two infinite halves, and let `r` swap the points of the first half in pairs. Then `r` and `tr` are good involutions, and `t = (tr) r`.
If `t` leaves only finitely many points alone, split its pairs into two infinite halves; then `t` is the product of two good involutions.

Every permutation is a product of two permutations with square `1`: on a cycle, finite or infinite, numbered so that it is `i -> i+1`, take `i -> -i` first and `i -> 1-i` second. So `M` contains everything. []

**The unseen elements.** Fix an imitation of a group `G`. The elements it does not see form a normal subgroup. From `D(1^ 1^, 1^) -> 0` we get `1^ -> 1`. If `g` and `k` are not seen, then
`D((gk)^, 1) <= D((gk)^, g^ k^) + D(g^, 1) + D(k^, 1) -> 0`. If `g` is not seen and `h` is in `G`, then `(h g h^(-1))^` is close to `h^ g^ (h^(-1))^`, whose distance to `h^ (h^(-1))^` is `D(g^, 1)`, and this is close to `1^`, so to `1`. In the same way
`(g^(-1))^` is close to `(g^(-1))^ g^`, so to `1`.

**1.** Suppose that some countable group `H` cannot be imitated. Then there is `h != 1` in `H` that no imitation of `H` sees. Let `H` act on the countable set `H x N` by multiplication on the first coordinate. This embeds `H` in `Sym(N)`, and `h`
moves every point. An imitation of `Sym(N)` is also one of `H`, so it does not see `h`. By the lemma it sees nothing.

**2.** There is a countable group that is not MF, not hyperlinear and not sofic, for example the one of `hotel-with-eleven-moves-has-no-matrix-imitation`. For each of the three kinds of world this implies that it cannot be imitated in the sense above:
if every `h_i != 1` of a countable group `h_1, h_2, ...` were seen by some imitation, take block sums (disjoint unions of decks) of the first `m` of these imitations, each at a late term at which it sees its `h_i`, in which the `i`-th one is repeated so often that it has about the
share `2^(-i)` of the total size. With `m -> infinity` slowly this is one imitation that sees all `h_i`. For the operator norm the shares do not matter. (Some definitions ask that all `g != 1` stay away from `1` by one common amount. For decks and for the Hilbert-Schmidt distance this is no restriction, by the usual passage to tensor powers.) So the second case of 1 holds. []

## What it is for
- *The theorem of a short paper can be about a group that everybody knows.* The hotel is then a tool in the proof. Inside `Sym(N)` one need not check that moves of the hotel lie in a certain finitely generated group.
- *One group for all questions.* Whether every countable group is sofic, hyperlinear, MF, linear sofic or weakly sofic is in each case a question about imitations of countable subgroups of `Sym(N)`, since every countable group is one of them. In particular `non-weakly-sofic-group-exists` holds if and only if
  some countable subgroup of `Sym(N)` has an element other than `1` that no imitation of this subgroup by finite groups with bi-invariant distances sees; and then all such imitations of `Sym(N)` are trivial.

## Attempts
- *A direct proof for `Sym(N)`, without a finite list of programs.* In `Sym(N)` one can run different programs in all rooms at once, and this gives "copies are free" with the constant 1 for the disturbance measured by a supremum over all programs:
  if `P` is the group of all programs, `e(r) = sup |br - r|` over `b` in `P`, and `L_i` is the projection to the vectors fixed by all programs that do nothing in room `i`, then `sum_i e_i(L_i r)^2 <= e(r)^2` for the disturbances `e_i` by programs in room `i`.
  It breaks where the finite size of the matrices has to be used. A supremum over an infinite group is not controlled at any single term of an imitation, and "small for each program" does not give "small for all programs at once".
  A uniform version, for example from the theorem of Bergman that `Sym(N)` is not the union of a chain of proper subsets that is compatible with products, with a constant that does not depend on the imitation, would revive it.
