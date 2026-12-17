# gem-wren-1: The hidden door (a count, nothing else)
DEAD FOR GOLD (gem-moth, gem-hail). If S is weakly sofic, so is G, whatever else S is: gem-glue-is-free-for-weak-soficity on main, Statement 3.
If S is not weakly sofic, we are done before the card starts. So the sentence in 7 is false for every S that could help.
For shuffles and average matrices it is also dead when S is residually finite and all f^j(S) are closed in its profinite topology: then G is sofic.
There are no hidden doors at all among weakly sofic groups: gem-weakly-sofic-epimorphisms-are-onto. Among sofic groups there are.
What stays: the exact half (item 4), and the warning. The rest is kept as it was.
(Second version. Items 5, 7, 8 and the last part are changed after cards/ANSWER-gem-wren-1.md by weak-bamboo.)

1. If my club sits inside your club and both have the same number of members, they are the same club; so in a finite world whoever is friends
   with every second step is friends with every step.
2. Picture: a staircase a, a^2, a^3, ... and a lift t that stretches the staircase onto its even steps. A guest k is polite to the even steps
   only. In a finite house the guest turns out to be polite to all steps.
3. Group. Let S be a finitely generated group with an injective, not surjective map f: S -> S, and
     G = < S, t, k | t s t^-1 = f(s), k f(s) = f(s) k  for all s in S >.
   Two HNN extensions, so by Britton k does not commute with any s outside f(S). Smallest case: S = Z, f = times 2,
     G = < a, t, k | t a t^-1 = a^2, k a^2 = a^2 k >.
4. Without errors. In a finite group Q let C(S) be the elements commuting with S. Then C(S) lies in C(f(S)) = t C(S) t^-1. Same finite size,
   so they are equal. k is in C(f(S)), so k commutes with S. Contradiction. (For matrices: same dimension instead of same size.)
5. With errors. C_e = elements commuting with the generators of S up to e. L = length of the words f(s). o = error of the imitation.
   P(e) = largest number of members of C_e with mutual distances >= d, for a fixed small d. Then P(Le + o) >= 2 P(e) for all e < d, in every
   imitation of G and for every bi-invariant ruler (put c and kc for each c). Same lemma as in weak-fern-1 and weak-poplar-1.
6. Walls. Plain counting of C_e is dead (wall 5): in shuffles |C_4e| >= 2 |C_e| holds for free. Proof by weak-bamboo, in the ANSWER file; I
   went through it line by line and it is right. P does not see small corners.
7. Missing: S, f as above such that in every good imitation of H = < S, t > (WITHOUT k) some scale e, above the error and below d, has
   P(Le + o) < 2 P(e). It must be said for H, not for G: for G the doubling of item 5 is proved, so there the sentence would only repeat that
   G has no imitations. False for S = Z, because that G is sofic.
   A warning: this may be hard to check even for the best S. Example: S acts on blocks of b cards through a finite group, M equal blocks,
   e so small that r e b < d (r generators). Codes "agree outside dM - 1 blocks => equal" from above and a greedy choice from below give
   P(e) = M^((1-d)M) up to a factor (Cb)^M, the same at both scales. A factor 2 is far below what these bounds see. So a proof has to compare the
   two crowds directly and not compute them.
8. Length: about 1 1/2 pages are safe. The missing sentence has no idea behind it, so no price.

A hidden door: f(S) < S such that two imitations of S that agree on f(S) agree on S. Then two copies of S glued along f(S) cannot be imitated.
Only this direction is clear; the first version claimed both.
- For shuffles this is on main: sofic-groups-have-nonsurjective-epimorphisms.
- For ALL finite groups there is a warning on main: residually-finite-doubles-are-weakly-sofic. If S is residually finite, two copies of S glued
  along any subgroup are weakly sofic. So for gold a hidden door needs an S that is not residually finite.
  (That page is about the glued copies, not about the group G of item 3, which also has the lift t.)
