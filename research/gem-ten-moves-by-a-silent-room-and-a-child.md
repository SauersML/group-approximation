---
rg: 2
id: gem-ten-moves-by-a-silent-room-and-a-child
kind: route
title: Without mistakes a lamp doubles the space that the crew leaves alone; with mistakes one room is silent, because noise adds up, and a child with two parents beats a player whom nobody should beat
target: gem-ten-moves-defeat-three-imitations
requires: []
---
The complete proof is `notes/short-proof/one-stroke/hotel.tex` (typeset: `hotel.pdf` in the same folder), ten pages. The group is the one on the claim page: the seven programs in `S`, the moves `sigma` and `p_0`, and a switch `x`. In `ten-moves.tex` the switch belongs to a lamp of room `*`, here to a lamp of room 0. But `p_0` exchanges the two lamps, so each switch is `p_0 x p_0` for the other one, and the ten moves generate the same group. The first section tells the whole proof almost without formulas.

**The reason, for matrices without mistakes.** Let `L` be the space of all matrices that the crew `S` leaves alone.
1. Room 1 looks like the whole hotel, so the crew in room 1 leaves a space `L_1` of the same dimension alone.
2. `L_1` contains `L`, and it contains `x^ L`, because nobody in room 1 notices the lamp in room 0.
3. The check `z_0` belongs to the crew. It keeps `L` and reverses `x^ L` if `c^ = -1`. So the two are at right angles, and `dim L >= 2 dim L`. But `L` contains the matrix 1 and has finite dimension.

That some groups have no such matrices was known long before. This is only the reason, not the result.

**The repairs, for matrices with mistakes.**
1. *Noise adds up.* If two crews commute and each move has square 1, the noise of both at once is at least the sum of the two noises, each at its quietest. The rooms from `i` on are as loud as the rooms from `i+1` on. So room `i` alone has noise 0.
2. *A fair game.* Players are lists of matrices with generations. The crew hardly disturbs a player, and a late generation is paid for with space. As `d` is finite, von Neumann's theorem gives a player whom nobody clearly beats.
3. *A child.* It has two parents, comes one generation after the later one, and the crew looks at it from a silent room. The lamp pays for the second parent. In a row of three the third one is later than both others with probability at most 7/16, so the child clearly beats the player. Contradiction.

**What is different from the text `ten-moves.tex` on the claim page.** There the contradiction comes from a list that is its own child, by a fixed point, and "copies are free" is used for many rooms. Here there is no fixed point: von Neumann's theorem stands where Brouwer's stood. Only one room has to be silent, and the case without mistakes comes first. The two parents, the row of three and the newcomer are the same in both texts, and so is the lamp, only in another place.

**The same proof on other pages.** `gem-one-silent-room-defeats-three-imitations` has the same silent room and game, and nearly the same child, for a finitely presented group over the hotel, and the group here is one of its quotients. `gem-a-lamp-doubles-what-the-crew-leaves-alone` has the case without mistakes for every field and with three conditions in place of the hotel. This route is the text to read first: one group, one proof, with the reason before the repairs.

**Where finite dimension is used.** In the case without mistakes, and in the lemma on the unbeaten player. Nowhere else.

**What is quoted.** Von Neumann's theorem on games for two (1928).

**Whose ideas.** The argument "at least itself plus something, so this is 0" is older. Using it for matrices that make small mistakes: nm-integers. Put into the hotel: tiny-1. "Noise adds up" as a lemma of its own: nm-integers. The child in a silent room, and the case without mistakes as the reason: nm-finite-groups. The hotel, the game and the child come from earlier pages, see `gem-each-matrix-family-has-a-later-quieter-child` and `hotel-with-eleven-moves-has-no-matrix-imitation`. What is known outside this project stands in Section 8 of the text.

**In Lean.** Theorem 1 is in Lean for this group, by fm-ness: `hotel_theorem` in `GroupApproximation/TwoTapes/Silent/Hotel.lean`, and `hotel_usual` for the usual definitions. Nothing is assumed: only the three usual axioms `propext`, `Classical.choice` and `Quot.sound`. lean-reader compared the statement with Theorem 1 of the text. The main steps are the same: one silent room, a fair game, a child with two parents, the lamp that pays for the second parent, and 7/16 in a row of three. Different, as fm-ness describes it:
- *The silent room (Lemma 4).* The same reason, noise adds up. But the average is made in finitely many rounds, one for all lists and all models, with explicit errors. The text takes shortest arrows and a limit.
- *The player whom nobody beats (Lemma 6).* In Lean the generations end at a highest number, chosen for each size `d`. Then Sion's theorem gives a player whom nobody beats at all. The text has finitely many players and von Neumann's theorem.
- *Order.* Lean works with fixed small errors, and cuts down to the part where `c` is near -1 only at the end.

An older proof of the same theorem, with a family tree, is `main_theorem` in `GroupApproximation/TwoTapes/Unseen/Theorem.lean`; nm-free-prob and lean-reader compared that statement with Theorem 1, too. `tenGroup_usual` in `GroupApproximation/TwoTapes/Silent/End.lean` is about a finitely presented group with ten letters that maps onto this one: that its relations hold here and that the ten letters generate this group are `relator_hotelLetter` and `closure_hotelLetter` in `Silent/Hotel.lean`. It has the letters of `gem-one-silent-room-defeats-three-imitations`, but not the same list of relations, so it doesn't cover the group of that page.

**A companion for school.** `notes/short-proof/one-stroke/silent.tex` (`silent.pdf`) proves only "not MF", for another group, given by finitely many relations, over a similar hotel, in four pages.
