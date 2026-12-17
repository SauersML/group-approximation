# Three know-alls: each of three friends knows as much as the other two together, half of the time. Then two of them do at once, and that is absurd.
Status: the finite lemma below has a complete proof (errors included, constant 1/2000). The bridge from "imitation" to the lemma is MISSING.

1. SENTENCE. Write a point as four boxes (a,b,c,d). A hotel move packs two boxes into one, so "a against b" looks exactly like "a against
   b and c together". No finite set of points can look the same after such moves.
2. PICTURE. Three friends a, b, c. By symmetry a knows at least as much as b half of the time. By the hotel, a knows at least as much as b AND c
   together, half of the time. The same for b and for c. But 1/2 + 1/2 + 1/2 > 1, so sometimes two are right at once. Then a >= bc >= b >= ac >= a:
   a already knows c. But c can be changed behind a's back (c -> c + a). Contradiction.
3. OBJECTS. Y an abelian group, not 0, with a bijection h: Y x Y -> Y, h(0,0) = 0. Points: Y^4 without 0. Moves: the 24 permutations of the boxes;
   the hotel H(a,b,c,d) = (a, h(b,c), d', d'') where h(d',d'') = d; the shear s(a,b,c,d) = (a, b, c+a, d).
   LEMMA. For every finite nonempty X in Y^4 \ 0 one of these 26 moves throws more than |X|/2000 points of X out of X.
4. WITHOUT ERRORS. Let X be invariant, x random in X. N_U(x) = how many points of X agree with x in the boxes U; "a knows at least as much as b"
   means N_a <= N_b. Swap: P(N_a <= N_b) >= 1/2. H turns it into P(N_a <= N_bc) >= 1/2; permute: also N_b <= N_ac and N_c <= N_ab. Two of them
   hold together with chance >= 1/4, say the first two: N_a <= N_bc <= N_b <= N_ac <= N_a. So all points with the same a have the same c. The
   shear keeps a and changes c, unless a = 0. And a = 0 has chance 0: by H, "b = 0" is as likely as "b = c = 0", so one empty box means all empty.
5. ERRORS. If every move loses at most a share e, then N changes under a move by a factor in [1-t, 1/(1-t)] except with chance e + 2e/t. After at most
   six comparisons "a knows c" becomes "more than half of the points with this a have the same c", and the shear still breaks that. No logarithm
   of |X| appears, which is the point: entropy would lose e log|X|, counting neighbours does not. Full text: page gem-no-still-finite-set-of-registers.
6. WALLS, read afterwards. 1: the finite number is |X|; in the infinite algebra there is no such X. 2: free groups etc. do not contain the moves
   acting on a finite X. 5, 7, 8: passed, only comparisons, nothing is added up. 6: 26 moves, fixed. 11: not touched, since the bridge is missing.
   NEIGHBOURS: gem-rascal-2 (m players) and gem-comet-4 (three suitcases) have the same election. New here: a place where the size is robust,
   and the shear, which forbids a tie. So the lemma is complete; their hole (a robust size in a model) is my item 7.
7. MISSING, exactly: a group G containing these moves such that every imitation of G yields a finite set (or finitely supported weight) Z and a map
   Z -> Y^4 \ 0 that almost respects the moves. Labels seen only up to a fixed depth are not enough: random labels (Haar measure on a compact Y)
   pass every test of fixed depth. So G must force the WHOLE label to be visible at bounded depth. I do not know such a G.
   And no soft recipe can do it: it would also work in the group's own von Neumann algebra and give an invariant weight, which the lemma forbids.
8. LENGTH. Lemma: one page. With a bridge: perhaps three. Uses no property (T) and cites nothing.
