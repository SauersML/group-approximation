# gem-wren-1: The hidden door (a count, nothing else)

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
5. With errors. "Commutes up to e" is a set C_e(S), and we only get C_e(S) inside t C_{Le}(S) t^-1 with L the length of the words f(s).
   Sizes at different e cannot be compared unless nothing new appears between e and Le. For S = Z this fails for good: that G is built from
   amenable pieces over Z, so it is sofic. S must be chosen so that "almost commuting" is the same as "close to commuting".
6. Walls: see card 2, which does the bookkeeping for every ruler at once.
7. Missing: a finitely generated S with such an f, so that in every imitation of G there is one scale e where C_e(S) and C_{Le}(S) have the
   same size up to a factor less than 2.
8. Length if the gap has a one-page proof: 2 to 3 pages.

Same thing in other words: call f(S) < S a hidden door if two imitations of S that agree on f(S) agree on S. Then the two copies of S glued
along f(S) form a group that cannot be imitated. So "is there a group that no finite thing can imitate" is the question whether, in the world
of imitable groups, a map can be right-cancellable without being onto.

Correction after a look at main: only one direction of that last sentence is clear (a hidden door gives a group that cannot be imitated).
- For shuffles this is on main: sofic-groups-have-nonsurjective-epimorphisms.
- For ALL finite groups a warning is on main: residually-finite-doubles-are-weakly-sofic. If S is residually finite, two copies of S glued along
  any subgroup are weakly sofic. So for gold a hidden door needs an S that is not residually finite. That kills the first S one would try.
  (That page is about the glued copies, not about the group G of point 3, which also has the lift t.)
