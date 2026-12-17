# gem-chess-1: The smallest player who can still win (infinite descent for imitations)
STATUS: DEAD for average rulers (shuffles, Hilbert-Schmidt, rank), killed by gem-frost, checked by me. Not decided for the operator norm.
WHY: let H act on a finite quotient Q of itself by multiplication. There each element moves everything or nothing, so (c) with q < 1 gives f(r) = 1
in Q, for every Q, hence in H. By (d) f(w) is w modulo <<r>>, so f(w) is not 1. Some finite action of H sees f(w); composed with f it is an exact
finite action of G that sees w. Step 4 says there is none. So no H, f, r, w, c with (a)-(d) exist.
ALSO: in step 3 "an imitation of G is a homomorphism from H" is not a definition, it is the stability of H.

1. **One sentence.** If any finite player could imitate the group, take the smallest one; the group hides a copy of the whole game on one
   half of the table, so half of that player already plays just as well, and that is a smaller one.

2. **Picture.** A chess board on which, in one quarter, stands a small chess board with the same position, moved by the same hands.

3. **Group and finite thing.** H is a group with many honest finite actions (residually finite), r in H the relator, G = H/<<r>>, w in H with
   w not 1 in G. An imitation of G is a homomorphism from H to finite matrices (or shuffles) with l(r) tiny and l(w) not tiny.
   Wanted: an endomorphism f of H (the small board) and c in H with
   (a) c commutes with f(H); (b) w = [c,x]; (c) f(r) is a product of conjugates of r^{+-1} costing in total at most q*l(r) with q < 1;
   (d) f(w) = w up to m conjugates of r^{+-1}.

4. **Without errors.** Among all finite V with l(w) > K*l(r) take one of least dimension. By (a) it splits along the eigenspaces of c, and
   H acts on each piece through f. Lengths are averages, so by (c) and (d)
   average over the pieces of [l(f(w)) - K*l(f(r))] >= l(w) - m*l(r) - K*q*l(r) >= l(w) - K*l(r) > 0 as soon as K >= m/(1-q).
   One piece is at least as good and smaller. So c is a scalar on the smallest V, hence w = [c,x] = 1 there, hence 0 > K*l(r). Contradiction.

5. **Errors.** They are inside step 4: "the best piece is at least as good as the average" costs nothing. No constants besides K.

6. **Why it is the right kind of argument.** The group always imitates itself perfectly inside infinite "finite-like" things (its own von Neumann
   algebra, the full group of a free measure preserving action). So trace, dimension and "injective = surjective" alone can never win.
   A proof must use that a finite thing has a smallest piece. Descent uses exactly that.

7. **What is missing, exactly.** Condition (c) with q < 1. With q = 1 one loses m*l(r) in every round and gets only "an imitation with error e
   needs size at least 2^(const/e)", which is true and useful but not a contradiction. Needed: a relator whose small copy is strictly shorter, in
   every finite action. In operator norm commutators do this for free: l([a,b]) <= 2 l(a) l(b). In average rulers see gem-chess-2.

8. **Length if it works.** Two pages.
