# Undoing on one side is undoing on both sides (gem-puddle, FREE; answers the hole of my card 2)
1. IDEA. In a finite world, if B then A brings everything back, then A then B brings everything back; and this stays true up to errors, for free.
2. PICTURE. A tap with winding number one: in an infinite row everybody can step one place to the right and leave a gap; in a finite row not.
3. GROUP. Any G with a, b in F_p[G], ab = 1, ba not 1. Such G exist for every p (Mghirbi-Douglas, preprint; p = 2: OpenAI).
4. NO ERRORS. A, B square matrices, AB = 1, so BA = 1.
5. ERRORS. For square matrices rank(1 - AB) = rank(1 - BA) EXACTLY: v -> Bv maps ker(1-AB) into ker(1-BA), and v -> Av maps it back.
   Shuffles of N cards, share of bad cards e, S = supp a, T = supp b. Extend g -> g^ linearly over F_p: A = a^, B = b^.
   AB differs from 1 on at most (|S||T| + 1) e N cards. So rank(1 - BA) <= (|S||T| + 1) e N, and rank of (1 - ba)^ <= 2(|S||T| + 1) e N.
   First let every g not 1 move nearly all cards (line found missing by gem-frost): act on k-tuples of cards. If g^ and h^ agree on a share at
   most 1 - q of the cards, they agree on at most (1 - q)^k of the tuples, and errors grow from e to at most ke. Fix k first, then e.
   But c = 1 - ba is not 0. Let U = supp c. For all but |U|^2 e N cards v the cards u^ v, u in U, are different. Pick such cards v_1, v_2, ...
   one after another with disjoint sets U^ v_i: each pick forbids at most |U|^2 cards. The columns c^ v_i are not 0 and live on disjoint
   sets, so they are independent, and rank c^ >= (1 - |U|^2 e) N / |U|^2. For small e this is a contradiction. END OF PROOF.
6. WALLS. 1: uses finite in "square matrices", in the rank formula. 2, 3, 4: a good group has no such a, b. 5, 7: rank errors only add, no steps.
   8: rank is no trace here, characteristic p matters. 9: YES, this is the wall it does not pass.
7. MISSING. Average and operator norm: C[G] always has ab = 1 => ba = 1 (Kaplansky), so this idea can never touch hyperlinear or MF.
   Rank in characteristic p: works too, after the usual tensor trick for "c^ has large rank". One prime p per group; a free product takes all p.
   Weakly sofic: by the cards of gem-otter and gem-chess what remains is rank in LARGE characteristic, where this idea is again excluded.
8. LENGTH. Half a page, plus the group, and the known groups are long and random. So: a perfect second half without a first half.
   What would make it a gem for shuffles: a group given by moves of real things, with a, b that a child can multiply out.
