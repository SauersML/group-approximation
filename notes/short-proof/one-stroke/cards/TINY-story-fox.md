# TINY-story-fox: twice as big as the biggest (the tiny non-MF proof as a story, every sentence a step)
STATUS: a telling, not a proof. The proof behind it is TINY-story-ink-2.md, and its box. Third version. gem-needle (BREAK) read the second one and found (12) and (17) false as told, and nothing false in the others.
Here (10), (12), (13), (14) and (17) are new. (12), (14) and (17) were changed again after story-mole's marks. gem-needle has not read the new form of these five.

## 1. The page
**The hotel.** (1) Every lamp has an endless address, and its first number is the room. Cross it out, and an address is left: every room looks like the whole hotel. (2) The staff has eight moves,
and each undoes itself: two mirrors of the row of rooms, a move that renumbers rooms inside rooms as rooms, a check that turns a coin if the number of lit lamps is odd, and these four done inside each of
the rooms 0, 1, 2, ... at once. (3) They are enough to do each of the eight in one room alone: do it in the rooms 0, 1, 2, ..., then in the rooms 1, 2, 3, ..., and only room 0 is left. They are also enough to do it
in the rooms 0, 1, 2, ... at once, since rooms inside rooms can be renumbered as rooms. (4) A switch works one lamp in room -1. It makes a difference of one turn of the coin whether we switch before or after the check of room -1.

**The imitation.** (5) Suppose rotations of a space with D coordinates imitate all this, with errors as small as we like; the story leaves these errors out. (6) Turning the coin means: reverse all arrows. (Why we may
assume this is in the box.) (7) A move acts on a table of D x D numbers like this: go back, use the table, go forth. (8) A table is itself an arrow, with D x D coordinates. So a bundle of tables that
uses no direction more than once, a *fair* bundle, has size at most D x D. (9) The table "do nothing" is not changed by any move: go back, do nothing, go forth, is nothing. (10) The *noise* in a bundle: how far each of
the eight moves pushes it, squared and added up. We allow a tiny share of the size, so twice the size may make twice the noise. Among the fair bundles that keep to this there is one, Z, such that no other is 1.5 times as big, or
else we could start with "do nothing", go on for ever and pass D x D.

**The quiet room.** (11) A move in room k pushes Z to another place, and the same move swaps the two ends of this push, so it reverses its own push. (12) Average Z over what the moves in the other rooms make of
it, in many rounds. The push of the average is the average of the pushes, and what is left of it after the last round we call push k. The middle between two different arrows of the same length is shorter, and a push cannot go on
getting much shorter. So after enough rounds the other rooms hardly change it. (13) The move in room j
reverses push j and hardly changes push k, so the two are nearly at right angles. (14) The push in all these rooms at once is the push in room k and then a push by the other rooms.
The second part is nearly at a right angle to push k, as in (13): the move in the other rooms reverses it and hardly changes push k. The first part is the push of room k before the first round. To compare it with push k we need one word: the *product*
of two arrows is the length of one times the shadow of the other on it. A round of averaging may be done to either of two arrows, their product is the same. Now multiply the push before the first round with what is left of it after
1, 2, 3, ... rounds. These numbers only go down, like stairs. Push k times itself is the number after twice as many rounds, since m rounds on both arrows count like 2m rounds on one. So it stands further down than the push before the first round
times push k. This means that the first part has on push k a shadow at least as long as push k. So, by Pythagoras, the one push in all rooms pays for all of them, or nearly.
(15) It takes at most five moves of the staff, so it is short, however many rooms there are. So in one of the first
thousand rooms the noise is less than half of what is allowed.

**Twice as big.** (16) In this room take the averaged Z twice, once as it is and once followed by the switch: the room does not notice a switch in room -1, so both make little noise. (17) How many rounds
are enough does not depend on Z, on D or on the noise that we allow. The averaging is made of staff moves, and they hardly push Z if we allow little noise. So the average is still nearly Z. The check of room -1 is
work of the staff, too, so it hardly moves the first bundle, and by (4) and (6) it almost reverses the second. Every arrow is the sum of a part that the check leaves alone and a part that it reverses, at a right angle to each other.
Keep of the first bundle only the parts that the check leaves alone, and of the second only the parts that it reverses: almost nothing is lost, room k does not notice this cutting, and now the two use different directions. So together they are fair, and
nearly twice as big as Z. (18) This room looks like the whole hotel, so there is such a bundle for the whole hotel, too. But by (10) none is even 1.5 times as big as Z. So there are no
such rotations.

## 2. Which step resists being told
| step | where it stands now |
|---|---|
| limit space, shortest vector, "so slowly that" (PROOF-gem-rivet, sections 2 and 4) | Could not be told. Gone in TINY-story-ink-2: sentence (12), finite, Pythagoras only. |
| the projection p to the part where the coin reverses (section 2) | Gone from the page: sentence (6). It is now in the box, and there it still needs the normal form of a rotation. |
| why the big push contains push k | **The hardest sentence, (14).** The simple reason, "all the pushes that we averaged have the same shadow on push k", is true only if the other rooms do not change push k at all. After finitely many rounds they still do a little, an average is made of long words, and these little changes add up. The right reason is story-mole's **staircase**: with v the first push, y = M^m v and c_j = <v, M^j v>, we have <v, y> = c_m >= c_2m = \|y\|^2. That a round may be done to either arrow is only stated in the story; the reason is that each averaged move undoes itself. That the numbers go down is only stated, too. |

**The box cannot be dropped.** Glue to any imitation some new coordinates on which every move does nothing. It is again an imitation of the group, for every group, and there no switch doubles anything. So on the way from an imitation of the group to the ten
rotations somebody must say in which part we look. The theorem about ten rotations does not have this problem, since (6) is built into it.

## 3. What is missing
- There are two kinds of small. The errors of the imitation are left out. The words "nearly", "hardly" and "almost" are about something else: the small noise that Z itself makes, and the finite number of rounds. These cannot be left out (gem-needle).
- Order of choices, which the story gives only in (17): first the number of rounds, then the allowed noise, then the errors of the imitation.
- Length: about 4700 characters, so 1.5 pages by gem-frost's corrected scale (3,050 a page). The wish was half a page. Each round of true answers has made it longer. For half a page one would have to leave out reasons.
