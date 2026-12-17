# TINY-story-hare: the hotel with twins (worst-case ruler only; every step is written; read by gem-frost: correct)
From PROOF-gem-rivet (fair bundles, twins with a lamp), with story-mole's wishes. New: one *score* in place of "large and quiet", and a *shortest average* with finitely many
rooms in place of the limit space. No sequences, no complex numbers, no convex sets, no projections named. The page is sections 0 to 5.
**ON MAIN:** claim gem-one-quiet-room-doubles-the-best-bundle with route -pf and review. Rule 4 was reworded after gem-frost's reading, as gem-frost asked; the new sentence has no reader yet.
**There are three tiny pages.** TINY-story-ink.md is shorter and has been read line by line, too (gem-ferry: correct). TINY-story-mole-2.md has the stronger theorem (ten rotations, four rules).
All three are the same proof, written at the same time. The only thing here that they do not have is the score |Z|^2 - B N(Z) in place of "fair, quiet and large".
**LENGTH, honestly: the goal of one page is missed.** Sections 0 to 5 have 9173 characters, about 3 pages in the type of PAPER.tex (gem-frost's count; I had said 2 to 2.5, which was too low). Sections 1 to 5 have 7825, PROOF-gem-rivet has 7234
there. So this is not shorter than gem-rivet's text. What it gains is only that the limit space, the closed convex set and the complex eigenvalues are gone.

## 0. The claim
An *arrow* has d coordinates, |v|^2 is the sum of their squares, <u,v> is the sum of the products of matching coordinates; <u,v> = 0 means "at a right angle". A *rotation* is a linear map of
d-dimensional space that keeps all lengths (mirrors count, too). A group is a collection of moves that can be undone and done one after the other; gh means: first h, then g. To *imitate* a finite list of
moves up to e is to choose a dimension d and for each move g in the list a rotation g^ such that |g^(h^v) - (gh)^v| <= e|v| for all arrows v, whenever g, h, gh are in the list.

**Theorem.** The hotel group G below has a move c, which is not "do nothing", a finite list and a number e0 > 0 such that in every imitation of the list up to e < e0 the rotation c^ moves each arrow v by
at most 2e|v|. *So no rotations can tell c from doing nothing: G is not MF.* (Unitary d x d matrices are rotations of 2d-dimensional space.)

**The idea.** Take the best bundle of arrows that the hotel staff hardly moves. Noise in all rooms at once is shared by the rooms, so one room is almost quiet. Give each arrow a twin with a lamp in ANOTHER
room: the quiet room does not notice, and twins are at right angles. So in the quiet room there is a bundle of twice the size. But this room looks like the whole hotel, so the best bundle was not the best.

## 1. The hotel
There is a lamp for every finite list of whole numbers, also for the empty list, which is in no room. The first number is the *room*: (3,-1,4) is in room 3. Cross out the 3, and you see that *each room looks like the whole hotel*. The cellar has endlessly
many more lamps. A *state* says which lamps are lit, finitely many, and has a sign + or -. The move c flips the sign. A *program* rearranges the lamps of the hotel (lit ones stay lit), and then flips the
sign if the number of lit lamps in some fixed set is odd. For a program b let b_k be "b in room k only", and b_+ "b in all rooms 0, 1, 2, ... at once". Programs that undo themselves:
- f swaps room k with room -1-k, and f' swaps room k with room -k, for all k;
- i swaps the lamps (k,l,...) and (m,...), for all k, l >= 0, where m = m(k,l) < 0 numbers the pairs k, l by the negative numbers, each used once;
- z moves nothing and flips the sign if the number of lit lamps in the hotel is odd.

The *staff* S are the seven programs f, f', i, f_+, f'_+, i_+, z_+. G consists of all products of these, c, the switch x of the lamp (-1), and moves g_1, g_2, ..., where g_k carries each lamp (...) of the hotel
to (k,...), and the cellar to all other lamps. We use:
1. *g_k s g_k^-1 = s_k*: go from room k to the whole hotel, do s, come back.
2. *Moves in different rooms commute.* So s_k commutes with x, with z_{-1}, with t_j for j not k, and with t_+ t_k, which is t in all rooms >= 0 but k.
3. *z_{-1} x = c x z_{-1}*, as x changes the number of lit lamps in room -1 by one.
4. *Each s_+ is a product of at most five staff moves, and all s_k and z_{-1} are products of staff moves.* If s = f, f' or i, then s_+ is staff. Otherwise s = b_+, and s_+ runs b on all lamps (k,l,...) with k, l >= 0.
   Now i carries these to the rooms below 0, and f from there to the rooms >= 0, where b_+ works. So s_+ = i f b_+ f i. Two mirrors make a step: u = f'f carries room k to room k+1. So for every s in S, s_+ (u s_+ u^-1) runs s
   once in room 0 and twice, which is not at all, in the rooms above. This is s_0, and s_k = u^k s_0 u^-k. In the same way z_0 = z_+ (u z_+ u^-1), as z_+ is staff, and z_{-1} = f z_0 f.

## 2. Tables are arrows, too
Fix an imitation. In suitable axes a rotation consists of turns in separate planes and of factors 1 or -1 on separate lines. As cc = 1, c^ done twice moves no v by more than 2e|v|. So each turn is nearly no turn or nearly a
half turn: c^ is, up to 2e, the factor -1 on the first m axes and 1 on the others. If m = 0, the theorem is true. *We suppose m >= 1 and look for a contradiction when e is small enough.*

As c commutes with g, g^ mixes the first m coordinates with the others by at most 3e. Now let H be all tables u with d columns and m rows (put zeros below). A table is an arrow with md coordinates. Moves act on tables from both
sides, "go back, do u, go there": g.u is the top part of g^ u g^^-1, and Xu is the top part of x^ u. This makes no table longer. We write a ~ b if |a-b| is at most a constant times e times the size of
the tables, *with the same constant for all tables*; here the worst-case ruler is needed. Then
   g.(h.u) ~ (gh).u,   |g.u| ~ |u| ~ |Xu|,   s_k.(Xu) ~ X(s_k.u) for k >= 0,   and   z_{-1}.(Xu) ~ -X(z_{-1}.u).
And the table 1 with ones on its diagonal, "do nothing", has g.1 ~ 1: go back, do nothing, go there.

## 3. The best bundle
A *bundle* Z is a finite list of tables. Its size |Z|^2 is the sum of the |u|^2, its *noise* N(Z) is the sum of |s.Z - Z|^2 over the seven s in S. (Moves act on each member.) Z is *fair* if no direction is used more than once:
the sum of <u,r>^2 over all u in Z is at most |r|^2, for every table r. If we add this up for the md tables r with a single 1, we get: **a fair bundle has size at most md.** Moves, X and averages keep bundles fair.

Let B be a big number, fixed before e, and **score(Z) = |Z|^2 - B N(Z)**. Let M be the least upper bound of the scores of all fair bundles. It is at most md, and more than 1/2, since the table 1, divided by its length, is a fair bundle of
size 1 with hardly any noise. Take a fair Z with score more than 9/10 M. This is positive, so *N(Z) < a, where a = |Z|^2/B*. Each staff move moves Z by at most the root of a, and a product of C staff moves by at most C times as much (~).

## 4. One of 1500 rooms is almost quiet
For a move g let b(g) = g.Z - Z, the arrow from Z to g.Z. Then b(gh) ~ b(g) + g.b(h): first the way to g.Z, then the way from there to g.h.Z. *If gg = 1, then g swaps the two ends, so it turns b(g) around: g.b(g) ~ -b(g).*

Look at the rooms k = 1, ..., n = 1500. Let O_k be the moves t_j (1 <= j <= n, j not k) and t_+ t_k, for t in S. They undo themselves, and by 2. they commute with all s_k. *We average over O_k to forget the noise of the other rooms.* A mean
of level q is an average of the bundles h.b(s_k), where h runs through some products of at most 2^q moves in O_k; one average for all seven s at the same time. The seven results together have a length; let l_q be the greatest lower bound of its
square. Then l_0 >= l_1 >= l_2 >= ... >= 0. So one of the first Q steps l_q - l_{q+1} is at most l_0/Q. Take such a q, and means y_k(s) of level q whose square of length together is at most l_q + l_0/Q. For h a product of at most 2^q moves in O_k,
the middle of y_k and h.y_k is a mean of level q+1. *The middle of two arrows of the same length is shorter, unless they are equal:* |y|^2 - |middle|^2 = |y - h.y|^2/4, which here is at most 2l_0/Q (~). So if Q is large, **every such h leaves y_k(s) in place,**
up to an error as small as we like compared with the root of a. We write = for this in the next four lines, and leave out the fixed s.
- *Different rooms are at right angles.* s_k turns b(s_k) around and commutes with O_k, so it turns y_k around. If j is not k, then s_j is in O_k. So s_j leaves y_k in place and turns y_j around. Rotations keep angles, so <y_k,y_j> = -<y_k,y_j> = 0.
- *One move sees them all.* g = s_+ s_k is in O_k and gg = 1. So g leaves y_k in place and turns b(g) around, and these are at a right angle, too. As s_+ = g s_k, <y_k,b(s_+)> = <y_k,b(g)> + <y_k,g.b(s_k)> = <y_k,b(s_k)>. In the same
  way <y_k,b(s_k)> = <y_k,h.b(s_k)> for all h in the average, so it is <y_k,y_k>.
- So b(s_+) = y_1 + ... + y_n + a rest, all at right angles. By Pythagoras |y_1|^2 + ... + |y_n|^2 <= |b(s_+)|^2 <= 25a, by 4., or at most 26a with all errors.
- For the seven s together this is at most 182a. *So there is a room k with |y_k(s)|^2 together at most 182a/1500 < a/8.*

Let Y be the same average of the h.Z. As s_k commutes with O_k, s_k.Y - Y ~ y_k(s). **So in room k the noise of Y is at most a/8 (~).** And Y is nearly Z: products of boundedly many staff moves, so |Y - Z| <= |Z|/100 if B is large.

## 5. Twins
Let P v = (v + z_{-1}.v)/2 and P'v = (v - z_{-1}.v)/2. Let W be the bundle of all Pv and all P'Xv, for v in Y: *each arrow and its twin with the lamp.*
- *W is fair.* For a table r the sum for W is at most |(r + r')/2|^2 + |(r - r')/2|^2 = (|r|^2 + |r'|^2)/2 <= |r|^2, where r' is r turned back by z_{-1}.
- *W is nearly twice as large as Z.* z_{-1} is a product of staff moves, so if B is large, it moves Z by at most |Z|/100. So Pv is nearly v. And it turns twins around: z_{-1}.(Xv) ~ -X(z_{-1}.v), so P'Xv is nearly Xv. Together |W|^2 >= 1.9 |Z|^2.
- *Room k does not notice the lamp.* s_k commutes with P, P' and X (~), so the noise of W in room k is at most 2a/8.

Room k looks like the whole hotel: let W' = g_k^-1.W. By 1. the noise N(W') is the noise of W in room k, at most a/4 (~). So W' is fair, and score(W') >= 1.9|Z|^2 - B a/4 - |Z|^2/20 = 1.6|Z|^2 >= 1.6 score(Z) > 1.4 M, if e is small enough.
But M was the least upper bound. This contradiction proves the theorem. **QED** *Order of choices: n = 1500, then Q, then B, then e. The list of moves is finite, as all products have bounded length.*

---
## The same as a general theorem (not new: it is the last paragraph of gem-fair-bundles-double-in-the-hotel on main, by gem-rivet)
Let c be a move of a group G that commutes with all of G, cc = 1, c not 1. Let S be a finite set of moves of G that undo themselves, and A all products of members of S. Suppose there are z in A, x in G, moves g_1, g_2, ... in G
and for each s in S a move s_+ in A, such that with s_k = g_k s g_k^-1, for all s, t in S and all j not k:
- s_k is in A; s_+ s_k undoes itself and commutes with t_k;
- s_k commutes with t_j, x and z; and z x = c x z.

Then G is not MF: in good imitations c^ is nearly "do nothing". The proof is sections 2 to 5, with z for z_{-1}. If S has h members and each s_+ is a product of at most L of them, then n > 8h(LL+1) rooms are enough
(here h = 7, L = 5, so 1456 < 1500).

## What still costs the most lines (shares of the text of sections 0 to 5)
1. **Section 4, one quiet room: about a third.** Two ideas in one: averaging to forget the other rooms, and Pythagoras. An idea that gives "one room is quiet" without averaging would save most.
2. **Section 1, the hotel: about a quarter.** Rule 4 and f, f', i are there only for one reason: a FINITE staff must be able to work in each single room and in all rooms at once. A staff that does this visibly would save 8 lines.
3. **Section 2, tables: about a sixth.** Two reasons: c^ = -1 has to be prepared, and the first quiet arrow has to come from somewhere (the table 1). A group with c^ = -1 for free would save 4 lines.
Sections 3 and 5 are short, and I see nothing to cut there.

## What is missing
- Shorter. The BREAK reader is found (gem-frost: correct, ANSWER-TINY-story-hare-frost.md). These were the places to attack: (a) "the middle of y_k and h.y_k is a mean of level q+1" and the bound 2l_0/Q; (b) the order n, Q, B, e, since l_0 is at most a constant times a and Q must not depend on B; (c) that ~ is used only for boundedly
  long products, although the averages may have any number of terms; (d) fair for W; (e) m >= 1 and "mixes by at most 3e".
- Quoted without proof: the normal form of a rotation (turns in separate planes, factors 1 and -1 on lines). Everything else is Pythagoras, averages and lower bounds.
- story-mole's test. Words I could not avoid: least upper bound, greatest lower bound, linear map, "in suitable axes".
- It is only for the worst-case ruler: "the same constant for all tables" is false for averages.
