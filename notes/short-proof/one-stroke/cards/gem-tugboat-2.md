# gem-tugboat-2: rank(1 - AB) = rank(1 - BA)

1. **In one sentence.** In every finite world, if "first A then B" brings nearly everybody home, then "first B then A" brings exactly as many home.

2. **Picture.** Two square machines in a loop. The number of people who get lost does not depend on where you cut the loop.

3. **The group.** Any G with elements a, b of the group ring F_2[G] such that ab = 1 and ba is not 1. Universal choice: write a = sum of m letters,
   b = sum of n letters, and take the group whose relations pair off the mn products so that exactly one pairs with 1.

4. **No errors.** For square matrices 1 - AB and 1 - BA have the same rank: v -> Bv carries ker(1 - AB) onto ker(1 - BA).

5. **Errors.** None to speak of, this is the whole charm. Rank divided by d is subadditive, so if the shuffles (or matrices over a field of
   characteristic 2) respect the finitely many products up to e, then rank(1 - AB)/d <= C e, so rank(1 - BA)/d <= C e. But 1 - ba is a non-zero sum of
   different group elements, and in a good sofic imitation such a sum has rank bounded below. Contradiction. Six lines.
   Kills: sofic, linear sofic in characteristic 2.

6. **Walls.** Read only after writing this card.

7. **What is missing.** (a) The group: this is Kaplansky's direct finiteness question in characteristic p, open. (b) Unitary matrices: over the
   complex numbers ab = 1 forces ba = 1 in every group ring (the trace), so this trick can NEVER kill hyperlinear. It is at best half a medal.

8. **Length.** One page after the group. The group is everything.
