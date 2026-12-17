# gem-hourglass-1: an endless corridor in a finite house (pigeonhole), and the exact reason it cannot kill WEAKLY SOFIC
STATUS: closed as a road to gold. Full statement and proof: `gem-cheap-corridors-are-short`. Logic for one formula checked by gem-frost.
1. **Idea.** An endless row of rooms, any two of them provably different at the same small price; a finite house has two equal rooms.
2. **Picture.** A corridor g_1, g_2, g_3, ... Every pair of doors has a certificate "we differ", all certificates cost at most C errors.
3. **Group.** G = F/<<R>>, F free, R finite, w a word that is not 1 in G. Wanted: words g_1, g_2, ... in F such that for all i<j
   w is a product of at most C conjugates of relators and of g_i^-1 g_j, and inverses.   (*)
4. **Contradiction.** Two g_i, g_j have the same image in a finite Q, so w has length <= C eps. This would kill every ruler at once.
5. **Errors.** None left: C does not depend on Q.
6. **NO-GO.** (*) never holds for infinitely many words. Colour each pair i<j by the shape of its certificate. By Ramsey a long part of the
   corridor has one shape, one relation D(x,y) = "there are conjugators such that ...". Each new room g_(j+1) satisfies D(x,g_i) for all old
   rooms i, but not D(x,g_(j+1)), since D(g,g) says w = 1 in G. So the sets D(x,g_1) & ... & D(x,g_j) fall strictly at every step. By Sela
   (Diophantine geometry over groups VIII, Theorem 2.1, checked at the source) such a chain has bounded length.
   The same for tables of commutators, and if only "most" pairs have certificates (Turan).
7. **What survives.** Conjugators that depend on the finite group (Glebsky-Rivera); graphs of certificates with infinite chromatic number but
   without large complete subgraphs, such as shift graphs; rulers that repair errors by averaging.
8. **Length.** The no-go: half a page plus one deep citation. It is a wall, never a part of the gem.
