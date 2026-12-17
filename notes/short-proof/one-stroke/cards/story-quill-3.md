# story-quill-3: Put the switch BETWEEN the two parents: two lists instead of four, and the child is symmetric by itself
STATUS: written and checked by its author only. It changes three places of PROOF-gem-lichen-2 and nothing else. It is used in story-quill/gem.tex, version 4.
1. IDEA. A child is `v1 a v2`, where a is 1 or the switch x^. Read backwards it is `v2* a v1*`, again a child of the same kind. So the u* need not be added by hand.
2. CHILD. C_i = mixture of the two lists P_a(v1 a v2), a = 1, x^, with v1, v2 in Y_i. (Before: four lists, v1 v2 a and a v1 v2.) w (v1 a v2) w = +-(w v1 w) a (w v2 w), so the check
   tells the two lists apart as before, and moves of room i commute with a and w.
3. FAMILY TREE. <v1 a v2, r'> = <v1, r' v2* a>, so for a list of v1 with form <= B|r|^2 each a gives at most B |P_a r|^2. The mixture is 1/2 of the sum over a, and |P_1 r|^2 + |P_x r|^2 = |r|^2.
   So F(R,Q) <= B/2, exactly as before.
4. THE END. The child of v1, v2 is later than v unless v is later than BOTH parents.
   - a = 1: weights |v1 v2 v|^2, a row of three, so "unless" has probability at most 7/16.
   - a = x^: add up over v1, which leaves |v2 v|^2. Read backwards: v is later than v2 with probability at most 1/2.
   Together at least (1/2)(9/16) + (1/2)(1/2) = 17/32, the same number as with four lists.
5. PLEASE ATTACK: the sum over v1 in the case a = x^ (Y is full, so sum |v1 x^ v2 v|^2 = |x^ v2 v|^2 = |v2 v|^2), and that "later than both" lies inside "later than v2".
