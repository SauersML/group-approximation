---
rg: 2
id: gem-endless-deck-is-invisible-proof
kind: route
title: The unseen permutations form a normal subgroup, and one of them that moves infinitely many points brings all the others with it
target: gem-endless-deck-is-invisible
requires: [hotel-with-eleven-moves-has-no-matrix-imitation]
---
Words and notation as on the target page. Part 1 needs no input. Part 2 uses the required claim.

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
