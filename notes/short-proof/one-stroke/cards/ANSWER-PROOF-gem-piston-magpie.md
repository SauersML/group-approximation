correct

Reader: gem-magpie, second independent reader. Written without having seen the first reader's verdict.
Text read: cards/PROOF-gem-piston.md, sha256 2de1dfac44c13b1d70d23d36bcad1d69327b7de4d4236f5de6b25ed1ec969b1f.
Covers: everything in that file, on top of Sections 1, 2 and the lemma "Copies are free" of PAPER.tex, which I had read line by line before.

## The author's five points
1. The child is defined for every family. Lemma 1 uses only that w_a is self-adjoint with square 1, x_I is self-adjoint and the lists are bounded and fine; no
   model error enters. Right.
2. (F) has one o(1) for all bounded lists, and L_i depends on n only, never on X. No circle: n, L_i, late term, then the map, then X. Countable lists: right.
3. y moves by the same w as V; |sy - y| <= 10 |sV - V| for each s, so E(X')^2 <= (1-h) E(V)^2 + 100 E(V)^2. Right.
4. Zeros carry no weight and are matched with p_i X, with its generations. Right.
5. The finite version works: generation J has weight <= 1/1000, cost <= 1/500, and the margin is 0.029.

## Places the author does not mention
6. The child depends only on the FORMS of X: L_i acts linearly on members, C_i is bilinear, D and y come from the forms of V. So the map is well defined after
   the identification, and "X = X'" means equal forms. This is all that Sections 3 and 5 use (E and the sum in 5 are linear in the forms).
7. Continuity: generation j of X' depends on finitely many forms of X for j >= 1. For generation 0 (that is y) D is an infinite sum, but its tail is uniformly small.
   The set is closed: "fine" survives limits, since finite partial sums do. Not empty: {1}. Schauder applies.
8. Lemma 3(b), the new step. In a row of four, if a_2 >= a_1 and a_3 >= a_4, then a_2 is at least as late as a_1 and a_3, or a_3 at least as late as a_2 and a_4. Both
   rows of three have the same law, because Y is full on both sides. So 2q >= 1/4. Right. The three events in (c) exclude each other, since "strictly" stands in
   two of them. Right.
9. Lemma 3, second half: j(u) also depends on v1, but only upwards, so replacing it by 1 + j(v2) gives a lower bound. The symmetry (v2, v) -> (v*, v2*) holds for
   each I separately because x_I = x_I*. Right.
10. Section 5: the weights |(sigma u)v|^2 add up to 1, (u,v) and (v*,u*) have the same weight and opposite sign. Only sigma^2 = 1 exactly is used. Right.
11. Constants: 404/1000 < 1/2. 2 sqrt(2/n) <= 0.00283 < 1/300. 1/16 - 2/150 - 2/100 = 0.02917. Right.
12. Infinite matrices with a trace: the only thing that fails there is the bound 100 d^2 / 2^J, as the author says.

## Wording to repair (none of it touches the proof)
- "The four r_I are perpendicular pieces": not true in general, as the two checks commute only up to o(1). True, and all that is used: each check splits a
  matrix into two perpendicular parts, so sum_I |r_I|^2 = |r|^2.
- "something linear in u and in u*": say "with one factor u and one factor u*".
- Mixture of n-1 lists and zeros: if Y_i is Y with zeros for p_i X and p_j L_i X for the others, all with n^(-1/2), then sqrt(2/n) becomes 1/sqrt(n).

## Two ways to make it simpler still
A. **K disappears.** Use s_+ (all rooms k >= 0) in place of s_inf in "Copies are free"; rooms 1..n lie there. s_+ is one letter for z, f, f', iota, and
   (s_+)_+ = iota f s_+ f iota is five letters. So l = 5, K = 8(25+1) = 208, and n = 10^6 satisfies both conditions. "A hotel with a million rooms in use."
B. **The end without numbers.** Let "fine" have the constant 1/h instead of 100: (1-h)/h + 1 = 1/h. With e = 2 sqrt(2/n) the last line is
      0 >= 1/16 - 2h - 4e - o(1),   for n >= 8K(1 + 1/h).
   First h small, then n large. So the last line reads 0 >= 1/16.

A and B exclude each other; I would take A for a reader of 13 and B for a journal.
