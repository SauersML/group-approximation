# gem-hourglass-1: an endless corridor in a finite house (pigeonhole), and the exact reason it cannot kill WEAKLY SOFIC
1. **Idea.** An endless row of rooms, any two of them provably different by the same amount and at the same small price; a finite house has two equal rooms.
2. **Picture.** A corridor g_1, g_2, g_3, ... Every pair of doors has a certificate "we differ", all certificates cost at most M errors.
3. **Group.** G = F/<<R>>, F free, R finite, w a word that is not 1 in G. Write [A]^M for products of at most M conjugates of elements of A and their inverses.
   Wanted: words g_1, g_2, ... in F with, for all i<j,   w in [R]^M [g_i^-1 g_j]^M.   (*)
4. **Contradiction.** Map F to a finite Q with every r in R of length <= eps. Two g_i, g_j have the same image, so by (*) w has length <= M eps.
   So w is small in every imitation. In a compact Q take g_i, g_j closer than eps. This would kill every ruler at once, weakly sofic included.
5. **Errors.** None left: M does not depend on Q. That is the whole charm.
6. **NO-GO (uses Sela's theorem as a cited fact).** (*) never happens for the universal price.
   For fixed R, w, M the set D(x,y) = "w in [R]^M [x^-1 y]^M" is a finite union of Diophantine sets over F.
   Sela (Diophantine geometry over groups VIII: Stability) proves that Diophantine sets are equational: a strictly falling chain of
   intersections D(x,g_1), D(x,g_1) & D(x,g_2), ... has length at most a constant N_D.
   With (*) the chain falls strictly at each step: g_(j+1) lies in D(x,g_i) for all i<=j, and not in D(x,g_(j+1)), because D(g,g) says w in <<R>>.
   So the corridor has at most N_D rooms. (To check: that his definition has the uniform constant and covers finite unions.)
   By Ramsey/Turan the same holds if only most pairs of rooms have cheap certificates.
7. **What survives.** For a special ruler (cards, average matrix size) prices can be lower than the universal price, because such rulers heal
   errors (majority vote, averaging). Missing: a group with a corridor whose certificates are cheap in THAT ruler.
   Lesson for WEAK: no argument "one bounded price for an infinite family closed under differences" can work with the universal ruler.
8. **Length.** With a corridor, half a page. The no-go is five lines plus one citation.
