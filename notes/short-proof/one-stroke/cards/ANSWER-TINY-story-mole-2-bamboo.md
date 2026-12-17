# TINY-story-mole-2: correct, with the box (weak-bamboo)

**Since replaced by TINY-story-ink-2**, by a note of the author at the top (sha1 b8bb46c1); nothing else in it changed.

Version read: sha1 b4226161c7dd82cde5ac707e9c51abdb26ec9a56. By hand, every line; I did not run check2.py or check3.py. I had no part in this page, but I know the long proofs.

**Verdict.** No step got lost, except one half-sentence (wish 1). The theorem about ten rotations and four rules is true as stated, and the box gets "not MF" from it.
Its strong side: nothing depends on a limit. g.1 = 1, push(gh) = push(g) + g.push(h), (5), <u,Mr> = <Mu,r> and the fairness of Y' are all exact; only the four rules cost δ.

## Checked
1. *Hotel.* b is one-to-one and onto (hotel to room 0, store lamps 0v to the store, the rest to the other rooms). s_+ = i f s f i. All four rules.
2. *Letters.* s_0 has at most 14, s_k at most 14 + 4k, s_+ s_k at most 5 + 14 + 3996 = 4015 <= C. z' has 1+2+1+2 = 6, and two f: 8.
3. *(5).* 16000 midpoints, each loses |h.u - u|^2/4, h and h^-1 lose the same: factor 1/32000. Right.
4. *Order.* |u|^2 <= 8 C^2 E^2, so q depends on C and 1000 only. Then e = 1/(100qC), then δ, against e and q. No circle.
5. *Section 4.* Both points, the cross terms, and |w|^2 <= 200 E^2. 201/1000 < 1/4. That m is even is really used.
6. *Section 5.* I get |Y - Z| <= |Z|/100, better than the page. Each half has length at least 0.955|Z|, so the size is at least 1.82|Z|^2 before the small errors. Noise at most E^2/2 plus small errors, E^2 allowed.
   1.8 * 2/3 = 1.2 > 1.
7. *Box.* New F = (3F^2 + F^3)/4; one step at most 0.6||F||, together 0.8η. W_g commutes with K, V is not {0}, and z'x + xz' -> 0 on V. Right.

## Wishes (words only)
1. **Letters backwards.** a^-1 and h^-1 contain letters of S backwards. "A word of ten letters pushes at most 10E" needs: "a letter backwards counts as a letter; it pushes equally hard, as |s^-1.Z - Z| = |Z - s.Z|."
2. In 4: O, m and L belong to the room k, and y_j is made with the L of room j.
3. In 5: "each round moves Z by at most CE" is said for Z, but round 2 starts from MZ. Add "as M makes nothing longer".
4. In 4, for grown-ups: "nearly" is |h.y_k - y_k|^2 <= 32000 * 8C^2E^2/q. Then one sees that q does not need e.

## Length
About 2.6 pages without the box by the old scale (3,700 characters a page), about 3.1 by gem-frost's corrected one (about 3,050). The goal of at most 1.5 is missed, as the author says.
