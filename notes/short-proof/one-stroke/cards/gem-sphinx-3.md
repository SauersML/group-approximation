# gem-sphinx-3: the hat pattern nobody ever sees
1. IDEA. Everybody wears a red or blue hat, looks at a few neighbours and writes down one colour. From the written colours one can find all hats again, yet one pattern is never written. With finitely many people that is impossible: count the lists.
2. PICTURE. 2^N hat lists go in, 2^N written lists come out, no two alike, so every list must come out.
3. GROUP. The people are the elements of G, the neighbours of g are g s for s in a finite set. Wanted: a local rule that is one-to-one but not onto (Gottschalk's question).
4. WITHOUT ERRORS. One-to-one on a finite set is onto.
5. ERRORS. If a share e of the people see a wrong neighbourhood, at most (constant)^(eN) lists are confused. The missing pattern is missing at cN separate places, so at most 2^N (1-a)^(cN) lists come out. For small e this is too few. One line of counting.
   Make the group FROM the rule: letters g_i, h_j, and a pairing of the products g_i h_j in which one product stays alone and is 1, and all others cancel in pairs mod 2.
   Then x = sum g_i, y = sum h_j satisfy x y = 1 over F_2. If y x is not 1 in that group, G is neither sofic nor linear sofic over fields with 2^k elements.
6. WALLS. Not read yet.
7. MISSING. One pairing whose group has y x not 1. This is Kaplansky's direct finiteness question, open. It does not reach hyperlinear or MF, since over the complex numbers x y = 1 always gives y x = 1.
8. LENGTH. One page plus the certificate that y x is not 1. Silver at best, because of 7.
