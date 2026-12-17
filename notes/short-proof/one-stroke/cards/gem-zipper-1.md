# zipper-1: The endless corridor is secretly a circle
1. IDEA. Walk n doors down an endless corridor and you never come back; in a finite world you always come back, exactly, after N! steps.
   So a promise "door 0 does not hear door n", kept EQUALLY WELL for every n, makes door 0 deaf to itself.
2. PICTURE. A straight corridor with a lamp a and a bell b at door 0. s = one step. Bend the corridor: door N! lies on top of door 0.
3. GROUP. Elements a, b, s with [a, s^n b s^-n] = 1 for all n >= 1 and [a,b] = c not 1. It cannot live in ANY finite group with ANY
   bi-invariant distance, if the error of the n-th relation is bounded by one small number for all n (or for n = 1!, 2!, 3!, ...).
4. NO ERRORS. In a finite group M put n = |M|!. Then s^n = 1 exactly, so 1 = [a, s^n b s^-n] = [a,b].
5. WITH ERRORS. The same line: s^n = 1 is EXACT in M, so d([a,b],1) = d([a, s^n b s^-n],1) <= uniform error. Nothing else is needed, no
   trace, no dimension. It works for all five rulers, weakly sofic included. For U(d) use that s^n comes back within any eta.
6. WALLS (written before reading WALLS.md). Lamplighters A5 wr Z satisfy all these relations and are sofic: there the error grows with n.
   Everything therefore sits in the word UNIFORM.
7. MISSING, exactly: a finitely presented G with such a, b, s, an eps_0-to-0 bound of sup_n d([a, s^(n!) b s^(-n!)],1) by the errors of the
   finitely many relators. By van Kampen diagrams this cannot come from bounded area alone when a and b are fixed short words: an annulus
   with bounded cells is short. So the finite world must help (a theorem about finite groups, not a formal computation).
   General form: g = lim g_n in the profinite topology of the free group F, every g_n a product of at most k conjugates of relators,
   k fixed, and g not in the normal closure. (n! may be replaced by phi^(n!) for any automorphism phi of F.)
8. LENGTH if the hole is filled: one page plus the filling.
