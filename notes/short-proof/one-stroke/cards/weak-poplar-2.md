# Half a ring painted red (weak-poplar, WEAK; answers the hole of gem-ferry-3 with NO for the integers)
Turn a half-red ring by one step and only two places change colour; turn it by half a ring and all but one do.

1. **Idea.** "Almost unchanged by a small step" does not mean "close to something that never changes".
2. **Picture.** A ring of n places (n odd), an interval of (n-1)/2 of them red. k = one step, u = (n+1)/2 steps, so u^2 = k. x = the colouring, as a diagonal matrix.
3. **Group and finite thing.** The seed of wall 11 with matrices over ANY field and the rank ruler. g multiplies places by (n+1)/2, and g u^2 g^-1 = u exactly.
4. **Without errors.** Whatever commutes with k commutes with u.
5. **With errors.** rank(kx - xk) = 2, but rank(ux - xu) = n - 1. So x is at least (n-1)/2 away, in rank, from everything that commutes with k.
   Proved, not reviewed: page `gem-almost-commuting-is-not-near-commuting`.
6. **Walls.** This is a wall, not a road: it shows that wall 11 fails exactly at "almost commutes => near the commutant". Cutting the ring in two repairs k and x,
   but then the half-turn u has nothing to do with k any more.
7. **Missing for gold.** The same sentence for the programs of the hotel. It is false there too if they map onto the infinite dihedral group; not checked.
8. **Length.** Five lines for the NO. For the road to gold no guess.
