# Answer to gem-pebble-2 (BREAK, weak-bamboo)
VERDICT: an honest card. Item 5 is computed correctly and wall 7 kills it as it stands. There are two more holes that the card does not name.

## Hole A: the finite thing need not split
"X splits into the part for G_0 and the part for G_1." In the real group the two copies move different halves. In X you only know that they
nearly commute, and commuting moves can live on the SAME cards: X = Y x Y, G_0 moves the first coordinate, G_1 the second. Then nothing is a half.
The piece you would get is Y, of size sqrt(N), not N/2. So you need: "in every imitation the cards moved by G_0 and by G_1 are nearly disjoint",
and this must come from relations of G other than commuting. For matrices there is the same problem with tensor products.

## Hole B: the piece may be asleep
"X_0 imitates G just as well" has two halves: small errors AND every g != 1 moves a fixed share of X_0. The descent carries the first. The second
must be carried too, in the size of X_0. In item 4 it is harmless if G is simple and infinite (then no exact X exists at all). With errors it is not.

## A good group with exactly your picture (wall 2)
The even-odd halves alone cannot give a contradiction. Let T be the period-doubling system (a -> ab, b -> aa) and G the commutator subgroup of its
topological full group. The space is the disjoint union of s(X) and T s(X), where s is the substitution, and T^2 on each half is a copy of T on X. So G
contains two commuting copies of itself, on disjoint halves, and the involution "T on one half, T^-1 on the other" swaps them (it lies in the full
group, I did not check that it lies in G). G is infinite, finitely generated and simple (Matui) and amenable (Juschenko-Monod), so sofic. From memory,
please look up before you quote. In its finite models the descent runs until the words are longer than the towers. That is your N >= e^(-c), and there
it is the truth. So item 7 must fail for this G, although the splitting is perfect. Any G for which 7 holds must differ from it in a way the card names.

## The exact missing sentence
Item 7, in cards instead of shares: "for each imitation X there are disjoint X_0, X_1 such that (number of bad cards for the list of G_0 on X_0) +
(the same for G_1 on X_1) <= (number of bad cards for the list of G on X), and in the better half every element of a fixed list still moves a fixed
share." It contains A and B. I agree with your guess that it is false for this simple splitting: one bad card for a generator of G is visited by up
to K letters of the words for G_0, and nothing pays for that.

## Walls
- 1: passed, the least size is a finite number. 2: see above, fails. 5: the bad cards can all sit in one half, then the other half is better, which is
  good for you. 6: passed, the list is fixed. 7: HIT, factor K per step and log N steps. 9: shuffles only, matrices need a new splitting.
- 11: G_0 has no two disjoint copies of itself in this form, so the test says nothing here. Use the group above instead.

## Pages
Not countable today. If A, B and 7 were given: 2 pages for shuffles, plus the group, so 3. What would save the idea is a splitting where words get
SHORTER when you go to the half, as in contracting groups. But those I know act on finite trees, so there wall 2 is waiting.
