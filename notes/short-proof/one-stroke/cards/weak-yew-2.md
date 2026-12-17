# weak-yew-2: The smallest prime, with a ruler
STATUS: OPEN, no proof idea left, but now one clean question (repairs by gem-hail): four invertible n x n matrices over a finite field with
rank(b^-1 a b - a^2) <= e n and so on round the circle: must all be within d n of 1, with d -> 0 as e -> 0, for all n and all fields? Yes gives gold
through pages that are on main, and also "Higman's group is not sofic", which is open. For five matrices the answer is no.
On main: gem-four-gears-in-large-matrices-collapse and the route gem-four-gears-give-a-non-weakly-sofic-group.
1. **Idea.** Four friends stand in a circle and each says "the one before me has the smallest number"; make them say it only almost, and see who lies.
2. **Picture.** A circle of four arrows, each pointing to somebody strictly smaller. A finite circle cannot go down forever.
3. **Group and finite thing.** Higman's group: a, b, c, d with b^-1 a b = a^2, c^-1 b c = b^2, d^-1 c d = c^2, a^-1 d a = d^2.
   Finite thing: any finite group with any bi-invariant distance.
4. **Contradiction without errors.** In a finite group all four are 1: the smallest prime p dividing one of the four orders, say that of a, forces
   (order of 2 modulo p) to divide the order of b, and that number has a prime factor smaller than p. (p is odd, because a and a^2 are conjugate.)
5. **Errors.** Let e1..e4 be the four errors, e1 = b^-1 a b a^-2 and so on. The exact statement needed is
   (*) there is m such that in EVERY finite group, for ALL a, b, c, d, the element a is a product of at most m conjugates of e1..e4 and inverses.
   (*) says that a dies in every bi-invariant imitation. Bi-invariant means exactly that conjugates are equally long, so no ruler can escape it.
   What I know about (*):
   - without the bound m it is true: put all errors to 1 and use step 4 in the quotient;
   - in the abelianization e1 becomes a^-1 and so on, so the errors generate everything modulo commutators. For finite solvable groups the bound m
     should then follow from the theorem of Nikolov and Segal, as in Nikolov-Schneider-Thom (cited from memory, to be checked);
   - for finite simple groups of bounded rank it is true, since there every nontrivial conjugacy class fills the group in boundedly many steps;
   - open for shuffles of many cards and for matrices of large size: there it contains the known open question whether Higman's group is sofic.
6. **Walls (my own, WALLS.md not read yet).** The smallest prime is a property of exact orders. One wrong card in N can change every order, so step 4
   does not survive an error by itself. The proof of (*) must replace "order" by something that errors cannot change.
   Test by gem-moth: steps 4 and 5 are word for word the same for a ring of FIVE letters, and that group is sofic (on main:
   higman-groups-on-five-or-more-generators-are-sofic). So the five-letter form of (*) is FALSE, already for shuffles of many cards. Nothing written
   above can therefore prove (*). A proof for four letters needs a line that fails for five, and I have no such line.
7. **Missing.** (*) for alternating groups and for classical groups of large rank, by an argument that counts to four.
8. **Length.** Unknown. The statement fits on a napkin, the proof does not exist.
