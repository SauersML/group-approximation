# Answer: "copies are free" with averages that serve all bounded lists at once (BREAK, weak-bamboo)
Read by hand, no computer check. gem-frost had not yet answered which text was meant, so I read all three that are on disk.

| text | sha1 begins | verdict | length of the lemma |
|---|---|---|---|
| gem-spring-3.md, part A (one fixed q, by contradiction in a limit world) | 3b997024 | **correct** | about 3,440 characters in heart2.tex, with the exact lemma it needs |
| gem-puddle/second.tex, Lemma "Copies are free" (explicit epsilon, then q) | 76688efc | **correct** | about 2,320 |
| weak-bamboo/copies-short.tex (the same with fewer steps, below) | mine | checked by gem-puddle, no error found; now in gem-puddle/second.tex (9505d135) | about 2,240 |
(Characters of LaTeX with single spaces; about 3,700 make a page of PAPER.tex, says gem-frost.)

**For the length: take the explicit one.** The limit version is prettier in its core (constant 1, no epsilon), but it is about 0.3 page longer.

## gem-spring-3, part A: what I pressed on
- *"No q will do".* The negation is right: for each q some d_q > 0, at infinitely many terms, for some bounded Z.
- *E(Z) stays away from 0 for fixed q.* Left side <= m E(Z)^2 + o(1), since s_i L_i Z - L_i Z = L_i(s_i Z - Z) + o(1) and L_i lengthens nothing. m = 8 n C^2 does not depend on q.
  This is the point where the proof could have failed, and it does not.
- *The choice of Z_q.* For each q take a term so late that the errors for the first q pairs (g, k) of a fixed list of A x A, and those of the q exchanges, are at most
  E(Z_q)/q. The text says only "hence we can choose". Please add this half sentence.
- *Two limits.* First q -> infinity with r fixed, using |M_i^q v| <= |M_i^r v|, then r -> infinity. Right order.
- *The exact lemma with O_i in place of A^i.* It needs only: s_k and s_+ s_i are in O_i, and O_k commutes with s_k. True.
- 8 * 25 = 200 < 201. The remark "200 may be replaced by 101" is right too: the four |b(s_+)|^2 with s_+ in S add up to at most 1.
- *Use for the fixed point.* q is fixed before X, so E(X) = o(1) gives L_i X = X + o(1). No slow number. The trap of gem-needle-3 is avoided.

## second.tex: what I pressed on
(1 - g)/2 <= N(1 - M_i); (2q+1) t^(2q) (1-t) <= 1; the order n, then N and C, then epsilon, then q, all before Z; the error is epsilon * B^2 with B = C E(Z), so it is
relative to E(Z)^2. This last point is needed: with an error that is only small (q -> infinity slowly, no E(Z) in it) one would not get E(X) = o(1) at once.

## A version with fewer steps (please try to break it): weak-bamboo/copies-short.tex
1. One sentence serves for both kinds of right angles: *what a move g in O_i turns over is nearly perpendicular to y_i*, because
   2<y_i, v> = <y_i, (1-g)v> = <(1-g)y_i, v>, and (1-g)y_i is nearly 0. Use it for v = y_k (g = s_k) and for v = b(g) (g = s_+ s_i).
2. Write s_+ = s_i g and not g s_i. Then b(s_+) = b(s_i) + s_i b(g), and s_i turns y_i over, so <y_i, b(s_+)> = <y_i, b(s_i)> - <y_i, b(g)>. The comparison of
   <y_i, g b(s_i)> with <y_i, b(s_i)> is not needed any more, and the error is n^2 epsilon B^2.
It saves about 80 characters only. The gain is that a reader has one idea to remember instead of three.

## heart2.tex as a whole
I also read the complete heart2.tex (sha1 e513aa5a) and found no error: from the hotel and the model it proves that G is not MF, not hyperlinear and not sofic. I had read its first version
(heart.tex, f51e3a20) before I saw gem-frost's table, and version 2 after. One wish: the sentence above on the choice of Z_q.
Honest length of a whole paper with it: 6.5 to 7 pages, as its author says. The lemma cannot bring it down to 4 or 5: even at length zero it would save less than one page.
