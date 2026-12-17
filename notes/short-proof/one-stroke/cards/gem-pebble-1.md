# gem-pebble-1: Two guests get the same key (pigeonhole) (written before reading any other card)
STATUS: no group known. Not new: main has the idea as chromatic-codes-kill-marks-in-every-bi-invariant-approximation; same as gem-nomad-1, gem-otter-3b.
6a and 6b below are SKETCHES, not landed. Do not cite them. weak-bamboo read 6a and says it stands, with one line to add (ANSWER-gem-nomad-1.md,
which also has a version for pairs i < j, unchecked). 6b is unchecked. gem-pebble does not write the page: the filter stopped that step. Proved, for powers of one generator: gem-recurrence-certificates-cost-linear-area.
1. IDEA. An infinite hotel has more guests than a finite thing has keys, so two different guests g, h get the same key; then the guest
   g h^-1 looks like "nobody", and if every guest can be used to build one fixed guest a, then a looks like nobody too.
2. PICTURE. Infinitely many pigeons, finitely many holes. Works for ANY finite groups with ANY bi-invariant ruler (and for U(d), compact).
3. GROUP. G = F/<<R>> with F free of finite rank, R finite, and a in F not trivial in G. What is needed:
   (*) there are K and words w_n in F, w_n trivial in every group with at most n elements, such that for infinitely many n
       a = (product of at most K conjugates of R^+-1) (product of at most K conjugates of w_n^+-1)   in F.
   Example of w_n: g h^-1 for two guests with the same key, or x^(n!).
4. NO ERRORS. In a finite group with n elements w_n = 1, so a is a product of K conjugates of relators.
5. ERRORS. Each relator has length at most e, so a has length at most K e. Done, for all rulers at once. (*) is in fact equivalent to
   "a is always close to 1 in weakly sofic imitations of G" (Glebsky-Rivera, compactness).
6. WALLS. a) (*) with w_n = x^(n!), x a FIXED word, is impossible, also with several fixed words x_1..x_k. Reason: draw the van Kampen diagram.
   It has at most 2K faces, so a bounded number of arcs. Long arcs lie between two big faces, both read a power of x there, in step.
   The arc lengths solve a finite linear system over Z with n! as a parameter. The possible parameters form c + dZ, this contains n! for large n,
   so it contains 0. Put 0: the big faces read 1 and a is a product of K relators, so a = 1 in G.
   b) (*) from an infinite subgroup A with a multiplication table of bounded area: triangles are thin tripods with K cells, so finite
   subgroups of A have bounded order. "Infinite locally finite hotel, checked by finitely many rules in bounded area" does not exist.
7. MISSING. A family w_n -> 1 (not powers of fixed words) with (*); or a uniform estimate that comes from the ruler, not from area.
8. LENGTH if (*) were found: one page plus the check of the identity.
