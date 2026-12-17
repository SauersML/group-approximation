# gem-ferry 3: all rulers are one ruler, and two primes beat every field
1. IDEA. For a group without normal subgroups all finite rulers are the same ruler (rank), and rank over any field is beaten by 2 or by 3.
2. PICTURE. A funnel: any finite group -> finite simple groups -> matrices over a finite field with the rank ruler. Two gates at the bottom, one
   marked 2 and one marked 3. A field whose own number is 2 has to go through gate 3, and the other way round.
3. GROUP. For p = 2, 3 a group G_p full of elementary abelian p-groups that kills rank imitation over every field of characteristic not p.
   G = a finitely generated simple group that contains G_2 x G_3 (every countable group sits in one).
4. WHY. Step A, as I remember a theorem of Nikolov, Schneider and Thom (uses the classification): an imitable group has a nontrivial quotient that is
   imitable by the groups PSL_n(q). For simple G this is G itself. On PSL_n(q) every invariant ruler is comparable with projective rank, and
   conjugation on matrices turns projective rank into rank. If n stays bounded, G is linear, so residually finite, no.
   Step B: over a field of characteristic not p a finite elementary abelian p-group is diagonal, so it has characters and a "measure"
   dim V_E / n on sets E of characters, exactly as for unitary matrices. So the unitary proof has a chance to work word for word.
5. ERRORS. Rank has a gift: there are no small nonzero numbers. The common fixed space of finitely many matrices is robust by itself.
6. WALLS. In characteristic p the p-groups are unipotent and have no characters; that is why two primes.
7. MISSING: the GAP of card 1 for the rank ruler: if rank(kx - xk) <= e n for the generators k, then x is within c(e) n, in rank, of the true
   commutant. The orthogonality that proves it for unitary matrices is gone: rank is not additive over blocks. (Dimension expanders.)
   Step A must be checked against the source before it is believed.
   CORRECTION (17 Dec, thanks to weak-poplar): as a sentence about all groups GAP is FALSE. It fails for the integers over every field, see
   gem-almost-commuting-is-not-near-commuting. It fails in the same way for the infinite dihedral group: on Z/n, n odd, take r(i) = -i,
   r'(i) = 1 - i, and x = 1 on the interval [-a, a], a = (n-3)/4 or (n-5)/4, and 0 elsewhere. x commutes with r, rank(r'x - xr') = 2, but
   whatever commutes with r and r' commutes with the shift r'r and all its powers, and one power moves the interval off itself. So x is at
   rank distance at least (2a+1) from the commutant. So GAP can only be asked for one special H, and H must have no such quotient.
8. LENGTH: A is a citation, B is as long as the unitary proof. This is a road to GOLD, not to short.
