# gem-pebble-2: The smallest imitation contains a smaller one (descent) (written before reading any other card)
STATUS: DEAD as it stands (weak-bamboo, ANSWER-gem-pebble-2.md). Factor K per step, log N steps. Two more holes: X need not split into halves
(two commuting copies can share the same cards, as in Y x Y), and the piece must still move a fixed share of its cards.
gem-moth (ZOO.md): the model group V of item 3 is sofic by a preprint, arXiv:2610.25415 (I have not read it). If so, item 7 is false for V.
The version with shrinking relators is closed on main: gem-shrinking-relator-descent-is-impossible. Same road: gem-chess-1, gem-otter-3.
1. IDEA. Take the smallest finite thing that imitates G with error e; show that a proper piece of it imitates G just as well. Impossible.
2. PICTURE. A Russian doll with no smallest doll. Fermat's descent, with finite things in place of numbers.
3. GROUP. G self-similar: G contains two commuting copies G_0, G_1 of itself, swapped by an element s of G (Thompson's V is the model).
   The finite thing X splits into the part for G_0 and the part for G_1; Hall's marriage theorem repairs the swap to a perfect matching.
4. NO ERRORS. An exact finite X of least size gives an exact smaller X_0. Contradiction at once.
5. ERRORS. The copy G_0 is written with words of length K, so (size N, error e) becomes (size N/2, error K e). After j steps
   (N/2^j, K^j e). This proves only N >= e^(-c), and faster shrinking only a faster lower bound, never "no N at all".
   What would do it: K = 1. Averaging over the two halves gives "one half is not worse than the mean", but the mean is K e and not e.
6. WALLS. Same place as error amplification for games: shrink the size and keep the gap. That is known to be very hard, not a napkin step.
7. MISSING. One group and one splitting for which the TOTAL error of the two halves, each measured in its own size, is at most 2e.
8. LENGTH. 2 pages if 7 holds. My guess: 7 is false for any finitely presented group with this simple splitting.
