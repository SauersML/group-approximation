# gem-needle-2: One higher than the best of FOUR already wins, so three switches are enough (replaces "best of six" and four switches)
**NOT NEW, AND OVERTAKEN.** gem-piston found the same bound (5/12) with the same proof, and it was on main before this card:
`gem-end-of-a-row-of-three-is-rarely-the-highest`. PROOF-gem-piston.md does better: two parents and two switches. Use that one.

1. **Idea.** In a row of three neighbours, the middle one is at least as high as both others with probability at least 1/6.
2. **Picture.** Three cats in a row on steps. By the mirror, the last is alone on top as often as the first. The middle one takes its sixth.
3. **Group and finite thing.** As in PAPER.tex. Only the list changes: H(Y) = mixture of the 8 lists YY x_I YY, I in {1,2,3},
   label j(u) = min(L, 1 + max of the four labels). It is full and symmetric if Y is.

4. **Lemma.** Y full, symmetric, honest. Then sum over v in Y, u in H of sgn(j(u)-j(v)) |uv|^2 >= 1/6 - 1/500.
   *Proof.* Y is full, so the weights with the same v3, v4, v add up to |v3 v4 v|^2. Draw a row a1,a2,a3 of Y with probability |a1 a2 a3|^2, and v = a3.
   If a1 or a2 has a label at least as high as a3, then u wins, unless j(a3) = L, which has probability <= 1/1000 (as in the paper).
   Let mu be the probability that a3 is higher than both others. The row a3*,a2*,a1* has the same weight, so a1 is higher than both others also with
   probability mu. The two events exclude each other, and both exclude F: a2 is at least as high as a1 and as a3. So 2 mu + P(F) <= 1.
   *P(F) >= 1/6.* Let C_j = sum of aa* over all a in Y with label higher than j. As Y is symmetric, it is also the sum of a*a. For b with label j,
   the rows with middle b in F have total weight <b,(1-C_j) b (1-C_j)>. Multiply out 0 <= |b - C_j b - b C_j|^2:
        2 <b,(1-C_j) b (1-C_j)>  >=  |b|^2 - |C_j b|^2 - |b C_j|^2.
   Let D_j = C_(j-1) - C_j, the sum of bb* and also of b*b over the label j. Add up over all b:  2 P(F) >= 1 - 2 sum_j tau(C_j^2 D_j).
   For C, D >= 0:  tau((C+D)^3) = tau(C^3) + 3 tau(C^2 D) + 3 tau(D C D) + tau(D^3) >= tau(C^3) + 3 tau(C^2 D).
   So 3 sum_j tau(C_j^2 D_j) <= sum_j tau(C_(j-1)^3 - C_j^3) = tau(1) = 1, as C goes from 1 down to 0. So 2 P(F) >= 1 - 2/3.
   Hence mu <= 5/12, u wins with probability >= 7/12 - 1/1000, and the sum is >= 2(7/12 - 1/1000) - 1 = 1/6 - 1/500. QED
5. **Honest.** Four factors, 8 patterns: (1/8) * 2 * 4 = 1. "Four factors cost exactly what eight patterns bring."
   **Errors.** All smaller than before: |s_i H_i - H_i| <= 4 |s_i L_i X - L_i X| + o(1), so 16K/n for 36K/n. Prize: 1/6 - 1/500 - 1/50 - 1/25 > 1/10.
6. **Walls.** Only a lemma inside the present proof; it passes or fails the walls together with it. 1: the lemma is true for any trace, d enters where
   it did. 8: still a game, no number that grows. 9: matrices, not only shuffles.
7. **Missing.** Nothing I know of. Two authors, no separate reader. My numerical test (random lists, also of 2x2 matrices) agrees, but was far from the
   extreme case, so it supports little; read the proof.
8. **Length.** The lemma is as long as the old one. The gain is one switch, one check, two factors. Going further: the mixture of Y x YY and YY x Y
   with labels in base 4/3 needs only three factors and two switches (3 * 4/3 = 4), prize 1/12. I think this is less simple, not more.
   Two factors Y x Y: my argument then gives 0, not more. Two do work if both stand on the same side, see PROOF-gem-piston.md.
