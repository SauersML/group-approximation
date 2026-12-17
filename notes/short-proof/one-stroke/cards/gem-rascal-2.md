# gem-rascal-2. The election with m players (why nothing can depend on the piece, at any scale)
**1. For a child.** Give a mark to every piece of a cake; bigger piece, mark at least as big. If chance does not see which piece is which, all marks
are equal, because "I alone beat all the others together" can be true for only one of m players.
**2. Picture.** m pieces, m candidates, each says "I beat the rest of you joined together" with the same chance q. So m q <= 1 for every m: q = 0.
**3. Group and finite thing.** G acts on a circle/Cantor set and moves any proper piece J to any other, and any pair of disjoint pieces to any other
pair (Thompson-like). K_J = the elements that live on J. In a finite model X every point x and every J gets a number b_J(x), for example the
size of the K_J-orbit of x.
**4. Lemma, complete.** Let b_J (J proper pieces) be random variables with values in ANY ordered set, with J in J' => b_J <= b_J', and such that the law
of (b_J, b_H) is the same for all disjoint pairs J, H that do not fill the circle. Then b_J = b_H almost surely.
Proof. q = P(b_J > b_H). Take disjoint J_1..J_m, not filling up. The union U_i of the others is again a piece, so P(b_(J_i) > b_(U_i)) = q.
Two of these events exclude each other: b_1 > b_(U_1) >= b_2 > b_(U_2) >= b_1. So m q <= 1.
**5. Errors.** With "bigger by the factor 1+t" and rules that fail with chance e: m q <= 1 + m^2 e. No moment, no bound on the size of b, no
compactness. This matters: log-sizes go up to log n and can escape on every scale (go down by one step on 99% of the points and jump up on 1%:
the Condorcet circle). An argument with ONE stretching t, "down by a factor 2 at each step", is killed by exactly this circle; an election is not.
**6. Walls.** Not read yet.
**7. Missing.** A size b_J(x) that is robust: the K_J-orbits must not depend on the bad points. That is what card 1 is for.
**8. Length.** Six lines.
