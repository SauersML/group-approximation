# gem-bakery-1: Two halves are bigger than one half (2/3 is not 1/2)
**1. Idea.** Cut a dough into three pieces that nobody can tell apart; glue two of them together and the glued piece again looks like the third one:
so it is the bigger one with chance 1/2 (same kind) and with chance at least 2/3 (it beats c unless c was the biggest of three). 1/2 is not 2/3.

**2. Picture.** The interval cut into a, b, c and some rest. Kneading (Thompson's V) moves any few disjoint pieces to any other few disjoint pieces, and
A = a+b is a piece like any other. Colour every point of the finite world by which piece is "biggest there".

**3. Group / finite thing.** Pieces a of the Cantor set, each with a finitely generated group H_a living on it, H_a and H_b commute when a, b are disjoint,
H_a x H_b < H_{a+b}, and the kneading group permutes (H_a, H_b, H_c) in every way and carries (H_{a+b}, H_c) to (H_a, H_c).
Finite thing: d x d matrices. k_a(p) = size of the irreducible block of H_a at a random point p of the d-dimensional space.

**4. Exact contradiction.** An irreducible block of H_{a+b} contains (block of H_a) tensor (block of H_b), so k_{a+b} >= k_a k_b > max(k_a, k_b) once blocks have
size at least 2. By symmetry P(k_c > k_a and k_c > k_b) <= 1/3, so P(k_{a+b} > k_c) >= 2/3. By symmetry of the pair, P(k_{a+b} > k_c) <= 1/2.
What it uses about finite things: ANY TWO SIZES CAN BE COMPARED. In an infinite (II_1) world two sizes may be incomparable, and nothing breaks.

**5. Errors.** The distance between 1/2 and 2/3 is a constant: 1/12 of the points may misbehave. No scale has to be chosen, no error is ever added up along a
chain. (The plain hotel count "n >= n^2" does NOT survive errors in the average norm: sizes 2^(2^i), i = 1..n, each on 1/n of the points, fool it.)

**6. Walls.** Not yet compared with WALLS.md (written before reading it).

**7. What is missing.** "Size of the block at p" has to be stable: if the generators of H_a are changed on a small share of the space, k_a may change only on a
small share. For H_a = Thompson's V itself I do not know this. It holds when almost-commuting with H_a implies being near something that commutes (idea 3).

**8. Length.** 2 pages if 7 has a half-page proof for a well chosen H_a.
