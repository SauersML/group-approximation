# weak-yew-1: Quiet rooms
STATUS: CLOSED as a proof. Only the wall in 6 is left (checked by gem-moth and gem-hail), on main as gem-quiet-zone-rules-hold-in-every-group.
1. **Idea.** In a finite world, two movers who each leave most of the room alone still leave most of it alone together, whatever they do.
2. **Picture.** A big room. Each person H has a quiet zone Fix(H) nobody of H ever touches. Zones of two people overlap in the zone of the team.
3. **Group and finite thing.** Shuffles of N cards, or invertible d x d matrices with the rank ruler. For a finitely generated subgroup H of G let
   noise(H) = the share (of cards, or of dimension) that is NOT fixed by the generators of H, in the limit of the imitations.
   - It does not depend on the generators: a word in quiet letters is quiet on the common quiet zone, whatever its length.
   - Conjugate subgroups are equally noisy. A subgroup is at most as noisy as the group containing it.
   - noise(<H,K>) + noise(H n K) <= noise(H) + noise(K).
     Reason: Fix(<H,K>) = Fix H n Fix K, and Fix(H n K) contains Fix H and Fix K; count the union, or the sum of the two spaces.
     If H n K is not finitely generated, take the supremum over its finitely generated subgroups.
   So a group whose subgroups cannot carry such a noise, with noise(g) >= c > 0 for every g not 1, is neither sofic nor linear sofic.
4. **Contradiction without errors.** Wanted: a pattern of conjugate subgroups for which these inequalities force noise 0.
5. **Errors.** They vanish: o(N) wrong cards move every quiet zone of a finitely generated subgroup by o(N). This is the beautiful part.
6. **Walls (my own, WALLS.md not read yet).** Fatal as it stands: EVERY group carries a perfect noise, namely noise(H) = 1 - 1/|H|, with 1 for
   infinite H. Check of the inequality: 1/|H| + 1/|K| <= 1/|H n K| + 1/|<H,K>|. If neither contains the other, both terms on the left are at most
   half of 1/|H n K|. If one contains the other, both sides are equal. So the four rules alone never give a contradiction, for any group.
   For unitary matrices with the average ruler the noise is not even defined: a move close to 1 may fix no vector at all.
7. **Missing.** One more rule for noise that holds in finite worlds and fails for 1 - 1/|H| in some group.
8. **Length.** Two pages if rule five exists. I do not have it.

What stays useful: any proof that uses only rules which a group acting on itself also obeys must fail. Say where finiteness enters, or stop.
