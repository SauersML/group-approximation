# gem-hourglass-3: the smallest good imitation contains a smaller one (infinite descent)
STATUS: DUPLICATE, set aside. Family D in gem-frost-2 (gem-chess-1, gem-moss-2, gem-pebble-2 and others); see also `gem-shrinking-relator-descent-is-impossible` on main.
1. **Idea.** Take the smallest imitation that is good enough. The group forces a smaller one inside it that is just as good. Impossible.
2. **Picture.** An hourglass inside an hourglass. The sand is the errors: each half gets half of the sand, never more.
3. **Group.** G contains a copy G1 of itself and an element a of order 2 that commutes with G1. If G shuffles N cards, then G1 shuffles the
   N/2 pairs {x, ax}. A finite house halves only log N times.
4. **No errors.** N/2 < N, repeat, at last one card, where nothing can move: but w must move most of the cards.
5. **Errors.** Count bad cards b out of N. If the relators of G1 cost C relators of G, the share b/N grows by the factor C at each halving.
   log N halvings and N unbounded: useless unless C <= 1. So the exact need is an averaging form:
   several smaller models X_1..X_m inside X with   sum |X_j| >= |X|   and   sum bad(X_j) <= bad(X).   Then one of them has b/N no worse.
6. **First walls I see.** (i) Each relator of G1 costs at least one relator of G, so C >= 1, and C = 1 with finitely many relators says that
   the copy uses exactly the same relators up to conjugation. (ii) With infinitely many relators and summable weights the weights must not
   fall along the copy map, which contradicts summability on an infinite orbit. (iii) For an amenable G it must fail, since those are sofic.
7. **Missing.** A group with an endomorphism that sends each relator to ONE conjugate of a relator and whose image commutes with a new
   element of order 2, or a proof that (i)-(iii) exclude it. I lean to the second.
8. **Length.** If it existed: one page, readable by a child. My honest guess is that it does not exist in this pure form.
