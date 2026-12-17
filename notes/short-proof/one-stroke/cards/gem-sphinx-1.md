# gem-sphinx-1: two people wear the same hat
1. IDEA. Infinitely many people, finitely many hat colours: two people wear the same hat. If "same hat" for ANY two people already forces z = 1, no finite world can hold the group.
2. PICTURE. An endless queue g_1, g_2, g_3, ... of group elements. A finite world Q gives each one a colour, its image. Two colours agree, and the riddle is lost.
3. GROUP. G = F/N with a finite list R of relations, z in F not in N, a sequence g_i in F and one number K such that for all i < j
   z is a product of at most K conjugates of members of R and of g_i^-1 g_j (and inverses).   (*)
   Finite world: ANY finite group with ANY bi-invariant distance. This would be GOLD. Compactness replaces "finite" for U(d).
4. WITHOUT ERRORS. Some i < j have the same image, so g_i^-1 g_j is 1 in Q, so z is 1 in Q.
5. ERRORS. Let every r in R be e-close to 1. Conjugation is free, so d(z,1) <= K e. One line, no constants.
6. WALLS. Not read yet.
7. MISSING. A group with (*). What I can prove against it:
   (a) g_i = s^i never works. Sketch: K faces, so finitely many ways to glue the long s^n-faces along long s-arcs. Arc lengths solve a linear system over Z. For n = m! the same gluing also has a solution with n = 0, and that writes z with R alone.
   (b) "u commutes with w at cost K" (u, w words that commute in G) holds only for w within bounded distance of the powers of u.
       So a rule that must hold for infinitely many people cannot be a commutation rule.
   (c) If (*) held for all g in F instead of a special queue, Merzlyakov's formal solutions give g_i = g_j = 1 and z in N.
   Escape: the queue may be known only inside each Q (as in Nikolov-Segal), not as one formula in F.
8. LENGTH. One page if (*) exists. I doubt that (*) exists in this naked form; the no-go (b) may be useful to others.
