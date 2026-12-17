# A hotel that fits into no finite space
**REPLACED: please read TINY-story-ink-2.md.** It is the same proof in the same frame, shorter and better told. What is only here: the repair T -> T(3 - T*T)/2 in the box, without eigenvalues, and averages that do not need hh = 1.


**The idea.** On paper two arrows fit at right angles to each other, in a room three, in d-dimensional space d. Our hotel takes arrows that its staff hardly moves, and
makes almost twice as many of them. So no finite space can imitate the hotel.

**1. The hotel.** Every infinite sequence of whole numbers (negative ones, too) is the address of a lamp. *Room* k has all lamps whose address begins with k. The lamp (3,-1,4,1,...) is in room
3. Cross out the 3, and you have an address again: **every room looks like the whole hotel.** Beside the hotel is a *store* with a second lamp for every address. At the desk lies a coin.
In a *state* finitely many lamps are lit, and the coin shows heads or tails. *Moves* change the state and can be undone. gh means: first h, then g. Our ten moves:
- f swaps room k with room -1-k, and f' swaps room k with room -k, for all k. Two mirrors make a step: **a = f'f carries every room to the next one.**
- i swaps the lamps klv and n(k,l)v for all k, l >= 0 and all addresses v. Here klv is the address "k, l, then v", and n numbers the pairs k, l >= 0 by the negative whole numbers.
- z turns the coin if the number of lit lamps in the hotel is odd.
- f_+, f'_+, i_+, z_+: here s_+ means "do s inside each of the rooms 0, 1, 2, ... at once". These eight moves are the *staff* S. Each of them, done twice, does nothing.
- x switches the lamp (-1,0,0,0,...) in room -1 on or off.
- b brings the whole hotel into room 0: lamp v goes to lamp 0v. The store fills what is left (its lamp 0v goes to lamp v of the store, its other lamps v to lamp v of the hotel).

**The staff can work in all rooms at once, and in one room.** For s = f, f', i, z the move s_+ is in S. If s is t_+ for one of these four t, let **s_+ = i f s f i.** This runs s in all rooms from 0 on, too:
s_+ has to run t on the lamps klv, for each pair k, l; i carries them to the negative rooms, f from there to the rooms from 0 on, and there s does it. Next, **s_0 = s_+ (a s_+ a^-1)**
runs s in room 0 only: in the higher rooms s is done twice, and that is nothing. And **s_k = a^k s_0 a^-k** runs s in room k only: go there, do it, come back. Let z' = f z_0 f be the check in room -1.

**The four rules.** For s, t in S and different k, j >= 0:
  (1) s_k s_k = 1 and (s_+ s_k)(s_+ s_k) = 1. ("1" is "do nothing". s_+ s_k runs s in all rooms from 0 on, except room k.)
  (2) s_k and t_j can be exchanged: s_k t_j = t_j s_k. The same for s_k and t_+ t_k. (They work in different rooms.)
  (3) s_k can be exchanged with x and with z', which work in room -1. **But z'x = x z' with the coin turned,** since x changes the number of lit lamps in room -1 by one.
  (4) (a^k b) s (a^k b)^-1 = s_k. (Carry room k onto the whole hotel, do s, and carry it back.)

**2. The theorem.** A *rotation* of d-dimensional space keeps all lengths; mirrors count, too. Suppose each of the ten moves gets a rotation. Then a word like f'f gets the product, and undoing gets the
rotation backwards. A rule *holds up to δ* if its two sides never move an arrow of length 1 to places more than δ apart. To turn the coin shall mean to reverse all arrows, so the end of (3) becomes **z'x = -xz'.**

> **Theorem.** There is a number δ > 0 such that in no dimension d there are ten rotations for which the rules (1)-(4), for the rooms 0, 1, ..., 999, hold up to δ.

**3. Tables are arrows.** A table u of d times d numbers is an arrow with d*d coordinates. <u,r> is the sum of the products of corresponding numbers; it is 0 at a right angle, and |u|^2 = <u,u>. A
word g moves a table: **g.u** means, turn every column of u by g, and then every row. This is a rotation of the space of tables. So <g.u, g.r> = <u,r>. Why tables? *Because one of them is never moved:* the table 1, with
1 on the diagonal and 0 elsewhere, which does nothing to any arrow. g.1 is "go back, do nothing, go there", so g.1 = 1. The switch shall turn only the columns; we write Xu.
Using a rule on a table u costs an error of at most 2δ|u|, for all tables alike. We shall use rules a certain number of times that does not depend on d. **δ is chosen last,** so small that all these errors together do
not matter. We write "=~" for "equal up to such errors". In this sense s_k.(Xu) =~ X(s_k.u) and z'.(Xu) =~ -X(z'.u).

A *bundle* Z is a finite list of tables. Moves act on each member; <Z,Z'> and the *size* |Z|^2 are sums over the members.
- Z is **fair** if the sum of <u,r>^2 over all u in Z is at most |r|^2, for every table r: no direction is used more than once. Take for r the d*d coordinate arrows and add up:
  **a fair bundle has size at most d*d.** Only here we use that d is finite. A moved fair bundle is fair (move r back instead). The average of fair bundles with equally many members is fair, since the list of the
  numbers <u,r> is averaged, too, and an average of lists is not longer than the longest of them.
- Z is **quiet** if the noise, the sum of |s.Z - Z|^2 over the eight s in S, is at most e^2 |Z|^2. The number e > 0 is chosen in 5 and does not depend on d.
The table 1, shortened to length 1, is a fair and quiet bundle of size 1. So there are such bundles, their sizes stay below d*d, and there is a least number B that none of them exceeds. Take a fair and quiet Z with
|Z|^2 > (2/3)B. *We shall make one of size 1.8 |Z|^2. This is more than B, a contradiction.*

**4. Some room hears almost nothing.** Let push(h) = h.Z - Z and E = e|Z|. So |push(s)| <= E for the staff. As ghZ - Z = (gZ - Z) + g(hZ - Z), we have **push(gh) = push(g) + g.push(h)**, and a word of ten letters
of S pushes at most 10E. All words s_k and s_+ s_k with k < 1000 have at most C = 5000 letters. So s_k could push 4000 times as hard as the staff. We show that in some room it does not.
If hh = 1, then h swaps the two ends Z and h.Z, up to small errors: **h.push(h) =~ -push(h).**
*Forgetting the other rooms.* For a room k let O be the 8000 moves t_j (j < 1000, j not k) and t_+ t_k, with t in S: all that is done outside room k. Let Mu be the average of all
the midpoints (u + h.u)/2 and (u + h^-1.u)/2, h in O. The midpoint of two arrows of the same length is shorter: |(u + h.u)/2|^2 = |u|^2 - |h.u - u|^2/4. An average is never longer than its members are on average (in squares). So
  (5)  |Mu|^2 <= |u|^2 - (1/32000) * (the sum of |h.u - u|^2 over h in O).
Start with u = the eight bundles push(s_k), s in S, written one after another. Do M again and again. The squared length goes down, but never below 0. Round number m leads from
"M done m times" to "M done m+1 times". Among the q rounds number 0, 2, 4, ..., 2q-2 there is one that takes away at most |u|^2/q. Take this m, let L be "M done m times", and y_k = Lu, with the eight parts y_k(s) = L.push(s_k). By (5), every h in O moves y_k by as little as we like, compared with E, if q is large. We say *nearly* for such errors.
- *The y_k are nearly at right angles.* Let j be another room. s_j works in room j, so by (1), (2) it reverses y_j(s). But it is one of the h for room k, so it nearly keeps y_k(s). A rotation keeps <y_k(s), y_j(s)>, and this one nearly
  turns it into its negative. So it is nearly 0.
- *y_k is contained in the push of all rooms at once.* h = s_+ s_k is in O. It nearly keeps y_k(s) and reverses push(h), so these two are nearly at right angles, as before. By (1) s_+ =~ h s_k, so push(s_+) =~ push(h) + h.push(s_k), and
  <push(s_+), y_k(s)> is nearly <push(s_k), y_k(s)>. Now add over s. As <u,Mr> = <Mu,r> and m is even, <u,Lu> = |M^(m/2) u|^2 >= |Lu|^2 = |y_k|^2.
Let w be the eight bundles push(s_+) together. As s_+ has at most 5 letters, |w|^2 <= 8*25 E^2. Multiply out, and use the two points:
  0 <= |w - y_0 - y_1 - ... - y_999|^2, and this is nearly at most |w|^2 - |y_0|^2 - |y_1|^2 - ... - |y_999|^2.
**One push in all rooms at once pays for all rooms.** Take q so large that "nearly" costs at most E^2 in the last line. Then the |y_k|^2 add up to at most 201 E^2. So one of the 1000 rooms has **|y_k|^2 <= E^2/4.** We keep this k and its L.

**5. Twice as many.** Let Y = L.Z. Y is an average of moved copies of Z, so it is fair. L uses only moves outside room k, so by (2) s_k.Y - Y =~ L.push(s_k) = y_k(s). So in room k the noise of Y is at most E^2/4, up to small errors.
L does at most 2q rounds, and each moves Z by at most CE. Choose **e = 1/(100qC)**. Then |Y - Z| <= |Z|/50, and z', a word of 8 letters of S, moves Y by at most |Z|/20.
Now hang a lamp in room -1. *This is another room.* Room k does not notice it, but the check z' does. Let Pu = (u + z'.u)/2, Qu = (u - z'.u)/2, and let Y' consist of **PY (lamp off)** and **QXY (lamp on).**
- *Y' is fair.* Turn everything back from Y' to Y: <Pu,r> = <u,P'r> and <Qu,r> = <u,Q'r>, where P' and Q' have z' backwards in place of z'. As Y is fair and X is a rotation, the sum of squares is at most
  |P'r|^2 + |Q'r|^2, and this is |r|^2, by (a+b)^2 + (a-b)^2 = 2a^2 + 2b^2.
- *Y' has size at least 1.8 |Z|^2.* z' nearly keeps Y, so PY is close to Y. By z'x = -xz' it nearly reverses XY, so QXY is close to XY. The distances are at most |Z|/40, up to small errors. So both parts have length at least 0.95 |Z|.
- *Y' is quiet in room k.* By (3) s_k can be exchanged with P, Q and X, and these make nothing longer. So the noise of Y' in room k is at most 2 * E^2/4, up to small errors.
Room k looks like the whole hotel: let Z' be Y' moved by a^k b backwards. Z' is fair and as large as Y'. By (4) the staff moves Z' as s_k moves Y'. So the noise of Z' is at most E^2 = e^2 |Z|^2 <= e^2 |Z'|^2. Z' is fair and quiet
and has size at least 1.8 |Z|^2 > B. Contradiction. **QED**

---
## Box for grown-ups: the group is not MF
G = all products of the ten moves and their inverses. The coin move c = z'x z'^-1 x^-1 is in G, c is not 1, cc = 1, and c commutes with G. Suppose G is MF: there are maps g -> g^ to unitary matrices with ||g^h^ - (gh)^|| -> 0 for all g, h, and
||g^ - 1|| not -> 0 for g not 1. Unitary d x d matrices are rotations of real 2d-dimensional space, with the same norm. Give the ten letters their g^ and words the products. Then every true equation between words holds with an error that tends to 0. Let R = c^. So R^2 -> 1.
Keep only terms where ||R - 1|| stays above a fixed positive number.
**Repair.** If a real square matrix T has η = ||1 - T*T|| <= 1/4, then there is a rotation W with ||W - T|| <= η. *Proof.* Replace T by T(3 - T*T)/2 again and again. With F = 1 - T*T, the new F is (3F^2 + F^3)/4, so its norm is at most ||F||^2, hence at most ||F||/4. One
step moves T by at most ||T|| ||F||/2 <= 0.6 ||F||. All steps together move it by at most 0.8 η, and the limit W has W*W = 1. If T is symmetric, so is W. If T and T* commute with a matrix, so does W. QED
- T = (R + R*)/2 is near R, as R* = R^-1 is near R. Its repair K is a symmetric rotation, so K^2 = 1, and K - R -> 0.
- For each letter g let T = (g^ + K g^ K)/2. It commutes with K, and it is near g^, since K g^ K is near R g^ R, hence near g^ R^2. Its repair W_g is a rotation near g^ that commutes with K.
Let V be the space of all u with Ku = -u. It is not {0} at late terms: u - Ku is in V for every u, so otherwise K = 1, and R would be near 1. All W_g map V to itself. On V they are ten rotations. There the rules (1)-(4) hold with errors that tend to 0, and z'x + xz' -> 0, since z'x is near R x z' and R is near K = -1.
This contradicts the theorem. So c^ -> 1 for all such maps, and G is not MF. QED

---
## What I, the reader of 13, can retell
"In the hotel every room looks like the whole hotel. Suppose rotations in some finite space could copy its moves. Collect arrows that the staff hardly moves, without using a direction twice. There is a limit how many you get. Take a collection that
nearly reaches it. A push in all rooms at once contains the pushes in the single rooms, at right angles, so a thousand rooms share one small push, and one room feels almost nothing. Now switch on a lamp in ANOTHER room. That gives a second
collection at right angles to the first, because the check there says plus for one and minus for the other. The quiet room did not notice. But the quiet room looks like the whole hotel. So there are twice as many, and that was impossible."
Where I still have to believe and not see: (a) that M can go to the other side, <u,Mr> = <Mu,r>. It is because h and h^-1 both occur in M; (b) that q, then e, then δ can be chosen in this order. I checked that none of them needs a later one.

## Honest list
- **Read by nobody but me.** gem-ferry is asked to look for lost steps. A BREAK agent who has not worked on it is still needed.
- Checked by small programs: all four rules on random states of the hotel, for all pairs of staff and rooms 0 to 2 (story-mole/check3.py); the averaging step (5), the choice of the round, and the repair on random matrices (story-mole/check2.py).
- *Whose ideas:* fair bundles and doubling are gem-rivet's. One push pays for all rooms: gem-spring. Finitely many rooms: gem-puddle. The table 1: story-ink. (TINY-story-ink.md has the same midpoint argument; it was written after reading TINY-story-mole.md and credits it, so it is not an independent find.) The minus sign
  in place of the coin move: the lead. New here: the theorem about ten rotations and four rules, so no sequences, no limits and no o(1) in the main text; averages that do not need hh = 1 exactly; one move b in place of all g_k; one repair for the whole box.
- *More general than the hotel:* sections 3 to 5 use only the four rules and the lengths of the words. Any group with such moves will do.
- *Length:* about 2.7 pages typeset, and 0.5 for the box, by counting characters against PAPER.tex. **The goal of 1 to 1.5 pages is missed.** TINY-story-ink.md comes to about 2.3 by the same count.
  The hotel and section 4 take most of it. I know no cut there that does not hide a step.
