correct. No step got lost in the shortening. Three places need a few more words (below); none of them changes the argument.
SECOND LOOK (17 Dec, after the author's repairs): places 1, 2 and the first half of 3 are repaired, the new sentences are right, and the length is stated. Still correct.
Only left, optional: in section 4 say why M is its own reverse up to o(1) (each h in O undoes itself).

Reader: gem-ferry, not involved in this card. Read: TINY-story-ink.md, line by line, against PROOF-gem-rivet.md.

LENGTH. 7,900 characters, by gem-frost's scale (3,700 a page) about 2.1 pages typeset, without the picture. The goal is 1 to 1.5. The card does not state its length; please add it.
Where it sits: hotel 1,800, "Some room hears almost nothing" 2,300, "Twice as many" 1,100, the rest 2,700.

WHERE A REFEREE WOULD ASK
1. Section 2, "put 1 or -1 in place of each eigenvalue". The page has just said that all matrices are real. A real rotation has complex eigenvalues, so the sentence does not fit.
   Repair: "c^ is nearly its own reverse, so replace it by B = (c^ + its reverse)/2, which is symmetric with BB near 1; put 1 or -1 in place of each eigenvalue of B, whichever is nearer."
   (Or TINY-story-mole's recipe B -> B(3 - BB)/2, without eigenvalues. I checked it: with D = 1 - BB the new D is (3DD + DDD)/4.)
2. Section 2, "As c^c^ -> 1". This needs 1^ -> 1 first: 1^1^ - 1^ -> 0 and 1^ is a rotation. One clause.
3. Section 4, last bracket: "b, n and q do not depend on e". b does, by its definition. What is true and enough: n, q and the BOUNDS for the b(g) do not depend on e. As e is fixed,
   the errors o(1)/e are again o(1).
   Also in 4, "M is its own reverse up to o(1)": add the reason, each h undoes itself, so h^ is nearly its own reverse.

WHAT I CHECKED, so that the next reader can look elsewhere
- Hotel: (s_+)_+ = w f s_+ f w, five members; s_0 = s_+ (e s_+ e^-1) with e = f'f; z_{-1} = f z_0 f; (1) for g_k with the annex; c is in G, central and not 1.
- (2), all four relations, with the same o(1) for all u. The projection p does no harm since g^p is near pg^.
- "At most the number of dimensions" is the only line that uses finite d. M lies between 1 and dim H at late terms.
- The averaging: |Mu|^2 <= |u|^2 - (1/4N) sum |h.u - u|^2 + o(1)|u|^2 by convexity. Among the q even i < 2q the drops add up to at most |u|^2, so one of them is at most |u|^2/q. i may
  depend on k and on the term; there are finitely many choices, so one error bound serves for all.
- Right angles: s_k is in the list O of every other room j < n, and commutes with its own L. <b(s_+), y_k> is nearly <b(s_k), L b(s_k)>, and i even gives >= |y_k|^2. This is why i has to be even.
- Order of the choices: n, then q (from bounds that do not know e), then e, then the late term. No circle.
- Numbers: 8 x 25 + 100 = 300 over 1000 rooms, so 0.3 < 1/2 in some room. z_{-1} moves Y by at most 3/100, so each half has length at least 0.975 |Z| and the size is above 1.9 |Z|^2.
  Noise: at most 2 x 0.3 e^2 |Z|^2 < e^2 |Z'|^2.
- 1.8 x (2/3) M > M. Contradiction.

FOR A 13-YEAR-OLD. The two rooms are kept apart loudly, as story-mole wished. Still hard: the true mirror in 2, and "nearly" in 4.
