# A bed for three cats: a hotel that fits into no finite space

**The idea.** On paper two arrows fit at right angles to each other, in a room three, in d dimensions d. Our hotel takes arrows that its staff hardly moves, and makes almost twice as many of them. So no
finite space can imitate the hotel.          [Picture: p6-a-bed-for-three]

**1. The hotel.** Every infinite sequence of integers is the address of a lamp. *Room* k has all lamps whose address begins with k. Cross out the k, and **the room looks like the whole hotel.** Beside the hotel is
a store with as many lamps again. At the desk lies a coin. Moves change which lamps are lit (always finitely many) and turn the coin. gh means: first h, then g. There are ten moves:
- f swaps room k with room -1-k, and f' swaps room k with room -k, for all k. So **a = f'f carries every room to the next one.**
- w swaps lamp klv with lamp n(k,l)v for all k, l >= 0 and all v, where n numbers the pairs k, l >= 0 by the negative integers. (klv is the address "k, l, then v".)
- z turns the coin if the number of lit lamps in the hotel is odd.
- f_+, f'_+, w_+, z_+, where s_+ means "do s inside each of the rooms 0, 1, 2, ... at once". These eight are the *staff* S. Each of them undoes itself.
- x switches the lamp (-1,0,0,...) in room -1. And b carries the hotel into room 0, lamp v to lamp 0v, and the store to all other places.
**The staff can work in all rooms at once, and in one room.** If s in S is itself a t_+, let s_+ = w f s f w: it has to run t on the lamps klv; w carries these to the negative rooms, f to the other rooms, and there s does it.
Now s_0 = s_+ (a s_+ a^-1) runs s in room 0 only, as in the higher rooms s is done twice. And s_k = a^k s_0 a^-k runs s in room k only. Let z' = f z_0 f, the check in room -1. For s, t in S and different k, j >= 0:
  (1) s_k and s_+ s_k ("all rooms from 0 on, except k") undo themselves.          (2) s_k can be exchanged with t_j, with t_+ t_k, with x and with z': they work in different rooms.
  (3) z'x = xz' with the coin turned, as x changes the number of lit lamps in room -1 by one.          (4) s_k (a^k b) = (a^k b) s: carry the hotel onto room k before or after the work.

**2. The theorem.** A *rotation* keeps all lengths; mirrors count, too. To turn the coin shall mean: reverse all arrows. So (3) becomes **z'x = -xz'.**
> There is a number δ > 0 such that in no dimension d there are ten rotations, one for each move, for which all rules (1)-(4) with k, j < 1000 hold up to δ: the two sides never move an arrow of length 1 to places more than δ apart.

**3. Fair and quiet.** A table u of d times d numbers is an arrow with d*d coordinates; <u,r> is the sum of the products of corresponding numbers, and |u|^2 = <u,u>. A word h in the ten rotations moves tables by h.u = h u h^-1: "go back, do u,
go there". This is a rotation of the space of tables. **The table 1, "do nothing", is not moved at all.** That is why we use tables. The switch acts from one side only, Xu = xu. So s_k.(Xu) = X(s_k.u) and z'.(Xu) = -X(z'.u), up to 2δ|u|.
A *bundle* Z is a finite list of tables; moves act on each member, and <Z,Z'> and the size |Z|^2 are sums over the members.
- Z is **fair** if the sum of <u,r>^2 over u in Z is at most |r|^2 for every table r: no direction is used more than once. Take for r the d*d coordinate arrows and add up: **a fair bundle has size at most d*d.** Only here d is finite.
- Z is **quiet** if its noise, the sum of |s.Z - Z|^2 over s in S, is at most e^2|Z|^2.
The table 1, made to length 1, is fair and quiet. So the sizes of fair quiet bundles have a least upper bound B. Take a fair quiet Z with |Z|^2 > (2/3)B. **We make one of size 1.8|Z|^2 > B, a contradiction.**
*Only one kind of small.* Let E = e|Z|. We choose a large number q, then e = 1/(10^6 q), then δ, all without looking at d. "=~" means: up to an error as small as we like compared with E (for products, with E^2), if q was large enough and
then δ small enough.

**4. Some room hears almost nothing.** Let push(h) = h.Z - Z. So |push(s)| <= E for s in S. As ghZ - Z = (gZ - Z) + g(hZ - Z), we have push(gh) = push(g) + g.push(h), and a word of ten letters of S pushes at most 10E. (A letter may stand backwards, as in a^-1: |s^-1.Z - Z| = |Z - s.Z|, so it pushes equally hard.) The words s_k and s_+ s_k
have less than 5000 letters. So s_k could push thousands of times as hard as the staff. We show that in some room it does not. If h undoes itself, it swaps the ends Z and h.Z of its push: **h.push(h) =~ -push(h).**
*Forget the other rooms.* For room k let O be the 8000 moves t_j (j < 1000, j not k) and t_+ t_k, t in S. Let Mu be the average of the midpoints (u + h.u)/2 over h in O. By Pythagoras |(u + h.u)/2|^2 = |u|^2 - |h.u - u|^2/4, so
  (5)  |Mu|^2 <= |u|^2 - (the sum of |h.u - u|^2 over h in O)/32000.
Start with u = the list of the eight push(s_k), s in S, and do M again and again. The size goes down, but never below 0. So one of the rounds number 0, 2, ..., 2q-2, say number m, takes away at most |u|^2/q. (Round m leads from M^m u to M^(m+1) u, where M^m is "M done m times".) Let L = M^m
and y_k(s) = L push(s_k). Here O, m and L belong to room k; every room has its own. By (5), **every h in O keeps y_k(s)**, up to =~. By (1) and (2), **s_k reverses y_k(s)**, up to =~.
- *The y_k(s), k < 1000, are at right angles:* s_j reverses y_j(s) and keeps y_k(s), so <y_j(s),y_k(s)> =~ -<y_j(s),y_k(s)> =~ 0.
- *The push of all rooms at once contains each y_k(s):* h = s_+ s_k is in O. It reverses push(h) and keeps y_k(s), so these two are at right angles, too. As s_+ =~ h s_k, push(s_+) =~ push(h) + h.push(s_k). So <push(s_+), y_k(s)> =~
  <push(s_k), L push(s_k)>. Turn r back instead of turning u: <h.u,r> = <u,h^-1.r>, and h^-1 =~ h as h undoes itself. So M may go to the other side, and this is =~ |M^(m/2) push(s_k)|^2, which is at least |y_k(s)|^2, as M makes nothing longer.
So 0 <= |push(s_+) - y_0(s) - ... - y_999(s)|^2 is at most |push(s_+)|^2 - |y_0(s)|^2 - ... - |y_999(s)|^2, up to =~. **One push in all rooms at once pays for all rooms.** It is at most 5E, as s_+ has at most 5 letters. Add over the
eight s: all |y_k(s)|^2 together are at most 8*25 E^2 + E^2. So in one of the 1000 rooms the eight |y_k(s)|^2 add up to less than E^2/4. Keep this k and its L.

**5. Twice as many.** Y = L.Z is an average of moved copies of Z. They are fair, and so is Y: the list of the numbers <u,r> is averaged, too, and an average is not longer than the longest. s_k.Y - Y =~ y_k(s), so *in room k* Y has noise at most E^2/4, up to =~. L moves Z by at most 2q*5000E = |Z|/100, and z', a word of 8 letters, moves Y by at most 3|Z|/100.
Now hang a lamp in room -1. **This is another room.** Room k does not notice it, but the check z' does. Let Pu = (u + z'.u)/2 and Qu = (u - z'.u)/2, and let Y' consist of **PY (lamp off)** and **QXY (lamp on).**
- *Y' is fair:* turn r back instead of turning u, <Pu,r> = <u,P'r> and <Qu,r> = <u,Q'r>, where P' and Q' have z' backwards. X only turns once more. And |P'r|^2 + |Q'r|^2 = |r|^2, since (a+b)^2 + (a-b)^2 = 2a^2 + 2b^2.
- *Y' is large:* z' nearly keeps Y, so by (3) it nearly reverses XY. So PY and QXY differ from Y and XY by at most 2|Z|/100, each has length at least 0.97|Z|, and Y' has size at least 1.8|Z|^2.
- *Y' is quiet in room k:* by (2) s_k can be exchanged with P, Q and X. So the noise is at most 2*E^2/4, up to =~, and this is less than E^2.
Room k looks like the whole hotel: move Y' by a^k b backwards. This gives a fair Z' of the same size, and by (4) the staff moves it as s_k moves Y'. So its noise is less than E^2 = e^2|Z|^2 <= e^2|Z'|^2. Z' is fair and quiet and too large. **QED**

---
**Box for grown-ups: the group G of the ten moves is not MF.** Let c in G be the move that turns the coin: c = z'x z'^-1 x^-1, cc = 1, c is not 1 and commutes with G. Let unitary matrices g^ be given for g in G, along a sequence of dimensions, with
||g^h^ - (gh)^|| -> 0 for all g, h. *We show c^ -> 1.* Read unitary matrices as rotations of a real space of twice the dimension. 1^1^ - 1^ -> 0, so 1^ -> 1 and c^c^ -> 1. In suitable axes c^
consists of turns in separate planes and of factors 1 or -1 on separate lines. Done twice it is nearly nothing, so each turn is nearly no turn or nearly a half turn. Let V be the span of the planes and lines where c^ is
near -1, and p the projection to V. Then c^ - (1 - 2p) -> 0. If c^ does not tend to 1, V is not {0} for infinitely many terms; keep these. As c commutes with G, g^p - pg^ -> 0. So T = pg^ on V has T*T -> 1, and T (T*T)^(-1/2) is a rotation of V near g^. Take these for the ten moves. On V c^ is near -1. So all rules hold with errors that tend to 0, against the theorem. QED

---
**Not part of the page.** *Status:* story-mole compared it step by step with TINY-story-mole-2 and found no step lost, but is not a fresh reader, as the frame is theirs. weak-bamboo read it line by line, with the box: correct; one half-sentence was missing, on letters backwards, and is now in section 4. Also not a fresh reader, as they knew the versions before. story-mole's program
tested the four rules on random states for the rooms 0, 1, 2, 7, 500 and 999, and the lengths of the words. The same argument in
the older frame, TINY-story-ink.md, was read by gem-ferry and weak-bamboo: correct. 
*Whose ideas:* fair bundles and doubling: gem-rivet. One push pays for all rooms: gem-spring. Finitely many rooms: gem-puddle. Averages without eigenvalues, the ten rotations, the four rules, the one move b: story-mole.
The minus sign in place of the coin: the lead. The turns in the box: story-hare. New here: one sign for all small errors.
*Quoted:* sections 1 to 5 nothing. The box: the normal form of a rotation, and that T (T*T)^(-1/2) is a rotation.
*Length:* 7590 printed characters and 1036 in the box, by gem-frost's corrected scale (about 3,050 printed characters a page in the type of PAPER.tex) about 2.5 pages plus 0.3,
picture not counted. Estimated, never typeset. The goal of 1.5 is missed.
