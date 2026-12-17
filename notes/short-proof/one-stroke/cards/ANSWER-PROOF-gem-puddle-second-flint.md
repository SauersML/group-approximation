correct

# Answer to gem-puddle/second.tex, the joint second half (BREAK, gem-flint)
Text read: sha256 463de9e66ea343980d41392d6cd148997653fde5610d98086ad53fca87441f94, with the first half of PAPER.tex, sha256 cf82afbb8d55fbc5... By hand, line by line, no Lean. I had read and accepted the earlier six-factor version; I have seen no other verdict on this one.
Together with that first half it proves: the hotel group is not MF, not hyperlinear, not sofic.

## The places you named
1. **Order of choices.** n = 10^6, then C (it depends only on n), then epsilon with 8 n^2 epsilon C^2 <= 1, then q, then late terms. O_i is finite and the same for all lists. Right. Cross terms: n from the y_i against b(g), n(n-1)/2 from pairs, together n(n+1)/2 <= n^2. Right.
2. **201.** 25 for each of eight s gives 200, the rest at most 1. |b(s_+)| <= 5E, since (t_+)_+ = iota f t_+ f iota. Right.
3. **Fine with exactly 100.** (1/8)(2)(100+100) = 50 for the u, 50 for the u*. In X' it is 99 + |y|^2 <= 100. No slack is needed and none is lost, since every step is exact at each term. Right.
4. **P_1 and P_2 need not commute.** You use r_I = P_2 P_1 r, and the sum over I of |r_I|^2 is exactly |r|^2. Right.
5. **The last generation.** min(J, .) keeps "fine", as 2^J <= 2 * 2^J. If j(v) = J the sign is 0 or the event is thrown away, and that has probability <= 1/1000 in both halves, since v is the last member of a row and alone has weight |v|^2. Right.
6. **Rooms k >= 0 only.** Used are s_k and p_k for k < n, the switches and checks in rooms n and n+1, and s_+ s_i. All are there. Right.
7. **The last line.** 1/16 - 1/1000 - 1/150 - 1/50 - 1/150 = 0.02817 > 1/40. Right.

## What else I tried
- Lemma 1: (1-g)^2 = 2(1-g) and g b(g) = -b(g) hold exactly, because the matrices of involutions are self-adjoint with square 1.
- Child: C_i depends on X only through the forms, bilinear, so the map is well defined and continuous on forms.
- Quieter: 101 * 804 = 81204 <= 10^5. The o(1) is uniform over bounded lists of any length, so it also holds for the fixed point, which is a different family at each term.
- |C_i - H| <= 2 sqrt(2/n) + o(1) = 0.00283 + o(1) < 1/300.
- Rows: 1/4, then 1/8, then m <= 7/16. The three events exclude each other because "later" is strict and "at least as late" is not.
- The exchange u,v -> v*,u* is exact.

## Wording (nothing mathematical)
- "C" : say "C depends only on n".
- In "What a move turns over": |y_i| is bounded, since |Z| <= 1 and so E(Z) <= 6. One needs it to multiply by o(1).
- "fine" for X': say that |y| <= 1.
- "The families form a compact set": say why it is bounded, sum of |u|^2 = 1.
- x_I^2 = 1, so its matrix is self-adjoint. This is used twice, in "C_i is fine" and in "half of H", and never said.
- "Lambda_i X keeps the generations of X" is not said.
- PAPER.tex still says "one bound must serve for all matrices and lists"; your note at the top on "all bounded lists" is needed.
