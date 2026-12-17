# gem-chess-3: There is only one ruler, and it is rank

1. **One sentence.** Finite groups come with millions of rulers, but a group that is one single piece (simple) and lives in any of them already
   lives in square tables of numbers with the ruler "how many rows are wrong"; so beat that one ruler and you have beaten them all.

2. **Picture.** A thousand locks, one key.

3. **Statement.** Let S be a finitely generated infinite simple group. If S is weakly sofic, then S embeds into an ultraproduct of
   GL_n(q) (n and q vary) with the ruler rank(a-b)/n. Hence: SOME GROUP IS NOT WEAKLY SOFIC if and only if some group has no imitation in
   the groups GL_n(q) with the rank ruler. (Every countable group sits in a finitely generated simple one; shuffles are matrices.)

4. **Proof.** (i) Nikolov, Schneider and Thom, "Some remarks on finitarily approximable groups": a nontrivial finitely generated group approximable
   by finite groups has a nontrivial quotient approximable by finite special linear groups. S is simple, so S itself. (ii) In SL_n(q) every
   invariant ruler is governed by the size of conjugacy classes (Liebeck and Shalev), that is by min over scalars z of rank(g - z)/n. If all
   generators are short in it, multiply by the scalars; then they all live on a small subspace (sum of the images of g-1) and fix the rest;
   restrict to it. So some generator is not short. (iii) Scalars: replace g by its action x -> g x g^{-1} on n x n tables. Scalars die, ranks stay
   comparable. (iv) A nontrivial homomorphism from a simple group is injective.

5. **What this buys.** To win gold, take the best proof for matrices and let it only count dimensions, over any field. If it uses that a
   finite p-group is diagonal, it works in every characteristic except p. Then take two primes: G_2 and G_3, both inside one finitely generated
   simple group S. In characteristic 2 use G_3, in every other one use G_2.

6. **Errors.** Only in (ii) and (iii), constant factors.

7. **What is missing, exactly.** For two primes p: a group G_p with no rank imitation over fields of characteristic not p. And (i) rests on the
   classification of finite simple groups, so the gold proof cites. The three-ruler proof does not need it.

8. **Length.** One page on top of a rank version of the main proof.
