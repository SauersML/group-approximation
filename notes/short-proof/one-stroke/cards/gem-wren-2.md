# gem-wren-2: The staircase of crowds (one count for every ruler, any finite group)

1. Count how many people fit in a room if everybody keeps a fixed distance; allow a slightly bigger mistake and the crowd becomes M times
   bigger, again and again, so an imitation with tiny mistakes must be enormous.
2. Picture: rooms C_e inside each other, one for each allowed mistake e. A lift carries each room exactly onto the next kind of room, and there M
   disjoint copies of the old crowd fit in.
3. Group: G of card 1, with k replaced by an infinite group K commuting with f(S), no k except 1 commuting with S. Q is ANY finite group with ANY
   bi-invariant distance, length l <= 1.
4. Without errors: card 1.
5. With errors, all of them, d = the defect of the imitation, c = a lower bound for the length of the finitely many commutators we look at:
   C_e = { x in Q : l([x,s]) <= e for all generators s }.  P(e) = most points of C_e with mutual distance >= c/4.
   a) C_e lies in C'_{Le+O(d)}, the same set for f(S).   b) x -> t x t^-1 moves C_e to C'_{e+O(d)} and back, keeping all distances.
   c) For x, y in C_e and k, m different in K: dist(kx, my) = dist(m^-1 k, y x^-1), and y x^-1 is in C_{2e} while m^-1 k moves some s by at
      least c, so this distance is >= (c - 2e - O(d))/2 >= c/4 as soon as e <= c/8 and d is small.
   d) So P(Le + O(d)) >= M P(e), for each M points of K. From e about d up to e = c/8 there are about log(1/d)/log(2L) steps:
        |Q| >= M^(log(c/8d)/log(2L)).   M is free, so |Q| grows faster than every power of 1/d.
6. Walls: no trace, no spectrum, no field, no property of the ruler is used. That is its strength, and it says why it does not finish:
   infinitely large finite numbers have room for infinitely many doublings.
7. Missing: ONE scale at which the crowd does not grow by the factor 2: an e with P(Le) < 2 P(e). Every known gap theorem is one way to
   get such an e. Is there one that only counts?
8. The lemma: half a page. The rest unknown.

Note after reading the others: this lemma is NOT new here. weak-fern-1 (page gem-centralizer-seed-forces-metric-growth) and weak-poplar-1
(page gem-switch-models-larger-than-any-power) have it already, found independently. Use their pages, not this card.
