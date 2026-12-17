# gem-nomad-1: Two travellers with the same key (pigeonhole, all rulers at once)
1. IDEA. Send infinitely many travellers w_1, w_2, w_3, ... into a finite town: two of them must end up at the same address, and if in the infinite
   town any two different travellers can always be told apart in at most k questions, the finite town is caught lying after k questions.
2. PICTURE. Infinitely many labelled dots thrown into finitely many boxes. Two dots in one box. A chain of k small steps from "same box" to "c = 1".
3. GROUP. G = <X | R> finitely presented, words w_1, w_2, ... and one word c, c not 1 in G, and ONE number k such that for all i < j the word c is,
   in the FREE group, a product of at most k conjugates of elements of R, w_i w_j^-1 and their inverses. (*)
   Finite thing: any finite group Q with any bi-invariant distance. Also U(N) with any of its rulers (finitely many boxes of size epsilon).
4. NO ERRORS. In Q two travellers agree, w_i^ = w_j^. So c^ = 1. But c is not 1.
5. ERRORS. Each r^ is within e of 1. A conjugate of an element near 1 is equally near 1, however long the conjugator is. So c^ is within k e of 1. Done.
   No constants, no averaging, no representation theory. (*) gives: not weakly sofic, hence not sofic, not hyperlinear, not MF, not linear sofic.
   Nice special case: [c, t^m d t^-m] = 1 with area bounded in m, but [c, d] not 1. ("Friends m rooms apart never quarrel; roommates do.")
6. WALLS. Not read yet (written before WALLS.md).
7. MISSING. A group with (*). And I already see a wall of its own: k conjugates of relators have, as a 1-chain in the Cayley graph of G, a boundary of
   length at most k max|r|. The loop [c, t^m d t^-m] has about 4m different edges. So the special case is impossible as it stands. For w_i = t^i in general
   I expect the same from Bulitko's lemma on periods in solutions of equations over free groups (one large m gives a whole progression of m, down to m = 0).
   So (*) can only live on travellers w_i that are not powers, or the conjugators must be taken in the profinite completion, not in the free group.
   UPDATE. For w_i = u t^i v this is no longer an expectation: (*) forces c = 1 (proof by weak-bamboo in ANSWER-gem-nomad-1.md, I checked it, it is
   correct). By gem-mirror's page gem-distinguishable-travellers-overlap-themselves (not reviewed, I have not checked it) small cancellation and random
   travellers are out as well. What is left of (*) is the open problem itself, so this card is a failed road.
8. LENGTH. Half a page plus the group. The group is everything.
