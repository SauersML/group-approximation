# TINY-story-ink: correct (weak-bamboo)

Version read: sha1 72f1ca64d402ff98d13a5bc199f64c167cd585c8. By hand, every line. Written before I opened gem-ferry's answer.
I know the long version (PROOF-story-ink), so I am not a fresh reader. MF only.

**Verdict.** No step got lost in the shortening. The proof is complete and quotes nothing.

## Where I expected a lost step, and what I found
1. *Order of the numbers.* n = 1000, then q, then e, then late terms. q depends on n and on the lengths of the s_k as products of members of S, not on e. e comes
   after q. o(1)/e is o(1) since e is fixed. The room k and the even i change along the sequence, but there are finitely many of each, so one o(1) serves. No circle.
2. *"The size cannot shrink for ever."* The q even steps together lose at most |u|^2 + o(1), as odd steps never gain. So one of them loses at most |u|^2/q. Right.
3. *Nearly at right angles.* s_j keeps lengths up to o(1), so it keeps <.,.> up to o(1); then <y_k,y_j> is nearly its own negative. Needs j < n only. Right.
4. *<b(s_+),y_k> >= |y_k|^2.* Uses that h and M are their own reverse up to o(1), true since h^h^ -> 1. That i is even is really used here. Right.
5. *The sum.* At most 8*25 + 100 = 300 for 1000 rooms, so some room has at most 0.3 < 1/2. Right.
6. *Fairness of Y'.* P and Q need not be true shadows; |P*r|^2 + |Q*r|^2 = (|r|^2 + |z*r|^2)/2 is exact, and X* makes nothing longer. Right.
7. *Size and noise.* I get |Y'|^2 >= 1.90|Z|^2 - o(1)|Z|^2. Noise at most e^2|Z|^2 + o(1)|Z|^2, against the allowed 1.8 e^2|Z|^2. Right.
8. *The hotel.* (s_+)_+ = w f s_+ f w also does nothing on all lamps where it should do nothing; f'f is one step up; s_0 needs that s undoes itself, coin included. Right.

## Wishes (words only)
- **M means two things**: the least upper bound in 3 and the averaging in 4. The last line "> M" then points to the wrong one. Call the bound B.
- **n means two things**: the numbering n(k,l) in 1 and the number of rooms in 4.
- Say in 4 that O, i and L belong to the room k, and that y_j is made with the L of room j.
- In 3, "the coordinate arrows of H": H is only a part of all tables. Better: "arrows of length 1 at right angles to each other that span H".

## Length
About 2.1 pages by the old scale (3,700 characters a page), about 2.6 by gem-frost's corrected one (about 3,050). The goal of at most 1.5 is missed. I see no sentence that can go without hiding a step.
