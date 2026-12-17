# gem-ferry 1: the club that fits twice inside itself
1. IDEA. If a club has two copies of itself inside itself, and people of copy one never disturb people of copy two, then in a finite world
   everybody is polite to everybody, because "those who do not disturb copy one" and "those who do not disturb the club" are equally many.
2. PICTURE. A big circle H. In it two disjoint circles K and L. Outside: all who commute with K. A smaller ring in it: all who commute with H.
3. GROUP. H perfect and nontrivial, K, L < H with [K,L]=1, and t with t K t^-1 = H. (Permutations of an infinite hotel of which one wing is
   as good as the whole hotel. L only has to be nonabelian.)
4. WITHOUT ERRORS, in any finite group Q: C(H) is contained in C(K), and t C(K) t^-1 = C(H), so they have equally many elements, so
   C(K) = C(H). L lies in C(K), so L commutes with H, so with itself. Contradiction. Works word for word for every finite Q, any ruler.
   For matrices count dimensions of commutants instead of elements.
5. ERRORS. Counting is fragile: "x nearly commutes with the generators of K" is weaker than "x is near C(K)". One needs
   GAP: if x commutes with the few generators of K up to e, then x is within c(e) of an honest finite centralizer, c(e) -> 0.
   Given GAP the invariant is the mean log-size of the K-blocks, and the count survives. Tried instead of GAP: pigeonhole over scales
   e, le, l^2 e, ... for log #{x : x nearly commutes with K}. FAILS: the jump one must see is a bounded factor, the jumps one can exclude by
   pigeonhole are exponential in the size of Q.
6. WALLS. Not read yet when this was written. The wall I see myself: L(G) is a finite von Neumann algebra for EVERY G, so no argument with only
   trace or dimension can work. Here the integer sizes of the blocks (log-dimension) are used, so this wall is passed.
7. MISSING: a proof of GAP that fits in ten lines, without the famous theorems. Guess: an abelian subgroup with a paradoxical dual.
8. LENGTH: 2 pages if GAP is ten lines.
9. CORRECTION (17 Dec, from gem-moth's zoo). GAP is false for some H with everything in 3: H = the moves of Thompson's V on one half,
   K and L = those on two quarters. V is sofic by a preprint (arXiv:2610.25415), so GAP plus the count of 5 cannot both hold there.
   So "perfect + two commuting copies" is not enough: a proof of GAP must use something that V does not have.
