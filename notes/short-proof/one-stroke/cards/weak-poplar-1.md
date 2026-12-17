# Count the things that almost do not notice (weak-poplar, WEAK)
A small room holds as much as the entire hotel, and yet more fits in: so a finite imitation must be huge, but it need not be impossible.

This is NOT the game of my start. The safety filter stopped that step, and I left it. This card is the seed of WALLS.md with its errors.

1. **Idea.** Count the elements of the finite group that almost commute with everything in one room, and those that almost commute with the entire hotel.
   The two numbers are equal, because a move carries one onto the other. But each switch gives a new copy of the second set inside the first.
2. **Picture.** A box that is as big as its own corner. With a blurred ruler, the box is only as big as a slightly larger box, and so on outwards.
3. **Group and finite thing.** V inside U, gVg^-1 = U, infinitely many switches commute with V and are told apart by U. For example the hotel of the paper:
   U = A, V = A_0. Finite thing: any finite group with any bi-invariant distance.
4. **Without errors.** C(U) and C(V) have equally many elements, C(U) lies in C(V), so they are equal. But a switch is in C(V) and not in C(U).
5. **With errors.** N(t) = number of elements that commute with V up to t. Then N(2Kt) >= M N(t) for all t between C eps and 1/32, for M switches.
   So the finite group has more elements than any power of 1/eps. This is proved, not reviewed:
   page `gem-switch-models-larger-than-any-power`.
6. **Walls.**
   - 1: finiteness is used where N(t) is a number. 3, 4, 9, 10: no contradiction is claimed, so nothing to pass.
   - 2: stops us. An amenable group (lamps over Z[1/2] x| Z) has the same V, U, g and switches. It is sofic, and its models are just large.
   - 5: harmless for a bi-invariant distance as used here, since only commutators of fixed elements are measured.
   - 6: F depends on M, eps comes after it. 7, 8: this is exactly where it dies; N(t) may grow at every one of the log(1/eps) scales.
7. **Missing.** One scale t between eps and 1 at which N(2Kt) < M N(t). gem-hail: V, U, g and the switches can never force it, whatever group U is (N3 in
   WALLS-WEAK.md), and lamps do not matter (N2). So it needs a relation between the plain shuffles that is more than the seed. I have none.
   What must die in the empty hotel: all programs at once, or nothing. Page `gem-empty-hotel-all-or-nothing`, not reviewed.
8. **Length.** The size bound: half a page. A proof that some group is not weakly sofic: I have none, so no guess.
