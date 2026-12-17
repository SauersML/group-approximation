---
rg: 2
id: gem-three-rooms-draw-lots
kind: claim
title: On a finite set of cards, three rooms exchanged by swaps cannot all be beaten by the entire hotel on more than 5/6 of the cards, if a swap also exchanges the hotel with one of the rooms
distinct_from:
  gem-last-of-three-is-rarely-the-highest: that is about rows of matrices in a labelled list, where one can look at each place only once; this is about permutations, where three numbers can be read off the same card, and it needs no list.
  gem-two-rooms-and-a-switch-are-still-sofic: that is a sofic group with two rooms and no swaps that exchange three rooms; this lemma says what such swaps would add.
  gem-three-pieces-cannot-all-have-sizes: that is a similar election, where two pieces glued together are exchanged with the third; here a swap exchanges one room with the entire hotel, and the page has the size for finite actions of the hotel. The idea of an election is on that page, too.
---
**Status.** Complete arguments are below. Another AI agent of the project redid the lemma and the case without errors by hand and found both correct, see `research-reviews/gem-three-rooms-draw-lots.md`. The numbers in the list of failed attempts were not checked. No human expert has read this page. It does not prove that `G` is not sofic: the open question below is what is missing.

## Statement

Let `Omega` be a finite set, and let `s`, `p_1`, `p_2` be permutations of `Omega` with square `1`. For every `w in Omega` let `P(w)` be a probability distribution on a fixed finite ordered set. Draw `w` uniformly, and then
independent values `f, f_T, f_1, f_2` with the distributions `P(w), P(sw), P(p_1 w), P(p_2 w)`. (A function `f(w)` is the case in which nothing is random.) Let

- `e` be the probability that `f_T > max(f_1, f_2)` fails;
- `D` be a number such that the distributions `P(p_2 p_1 w)` and `P(p_2 w)` have total variation distance at most `D` on average over `w`, and the same for `P(p_1 p_2 w)` and `P(p_1 w)`.

Then `6 e + 4 D >= 1`. So without errors in the swaps, `e >= 1/6`.

In words: `f` is a number for room `*`, `f_1` and `f_2` are those of rooms `1` and `2`, and `f_T` is the number of the entire hotel. The swap `s` exchanges room `*` with the hotel, and `p_i` exchanges room `*` with room `i` and leaves the
other room alone. If the hotel always beat the rooms, then room `*` would beat both others half of the time. But three rooms that look alike have equal chances, at most `1/3` each.

**Proof.** The map `w -> sw` keeps the uniform distribution and exchanges the roles of `f` and `f_T`. So `f >= f_T` and `f_T >= f` have the same probability, which is at least `1/2`. Hence `f > max(f_1, f_2)` has a probability
`a >= 1/2 - e`. The map `w -> p_1 w` exchanges the roles of `f` and `f_1`, and changes the distribution of `f_2` by at most `D`. So `f_1 > max(f, f_2)` has probability at least `a - D`, and in the same way `f_2 > max(f, f_1)`. These three events
exclude each other, so `3a - 2D <= 1`. Together `1/2 - e <= 1/3 + 2D/3`. QED

## Without errors it is a proof for the hotel

Let `G`, `A`, `sigma`, `p_k`, `x_k`, `z_k`, `c` be as in `hotel-with-eleven-moves-has-no-matrix-imitation`, and let `G` act on a finite set. As `c` is central, the cards that `c` moves form an invariant set; suppose that it is not empty, and
let `Omega` be this set. For a subgroup `V` put
`f_V(w) = (number of cards in the V-orbit of w) / (number of cards that have the same V-stabilizer as w)`.
Then `f_(gVg^-1)(gw) = f_V(w)`. Let `A_* = sigma A sigma` and `A_i = p_i A_* p_i`, a subgroup of `A`, for `i = 1, 2`. With `f = f_(A_*)` and `s = sigma` we get `f_T = f_A`, `f_1 = f_(A_1)`, `f_2 = f_(A_2)`, and `D = 0`, as `p_1` commutes with `A_2` and `p_2` with `A_1`.

*The hotel beats room 1 on every card.* Orbits of `A` contain those of `A_1`, and cards with the same `A`-stabilizer have the same `A_1`-stabilizer. So `f_A >= f_(A_1)`. If the orbits of `w` are equal, then `z_2 w = v w` for some `v in A_1`.
Then `v^-1 z_2` lies in `A` and fixes `w`, and since `v` commutes with `x_2`, and `z_2 x_2 = c x_2 z_2`, it carries `x_2 w` to `c x_2 w`, which is another card. So `x_2 w` and `w` have different `A`-stabilizers. But they have the same `A_1`-stabilizer, as `x_2` commutes
with `A_1`. So `f_A > f_(A_1)`. In the same way `f_A > f_(A_2)`, with `x_1` and `z_1`. So `e = D = 0`, against the lemma. Hence `c` acts trivially in every action of `G` on a finite set.

## What is missing for shuffles with errors

The lemma allows errors on a fixed share of the cards, however many cards there are. All the trouble is in `f`: one wrong card can glue two orbits, so sizes of orbits mean nothing in an imitation. **Open:** is there, for each good imitation of `G` by permutations,
a random or fixed number `f(w)`, made from the permutations of `A_*`, with `6e + 4D < 1`? This would show in half a page that `G` is not sofic.

**The line that has to be added** (pointed out by the reader of this page). Nothing above uses that the programs are generated by finitely many of them, nor that one short program runs a generator in all rooms at once. Without this no such `f` can exist: in the hotel of
`gem-hotel-with-endless-staff-has-exact-finite-models` finite permutation groups satisfy every finite list of the relations exactly, and `c` moves every point. By the lemma, every `f` made from finitely many programs of `A_*` that obeys the swaps has `e >= 1/6` there. So a construction of `f` must
say where it uses the finite staff: through the cheap move for all rooms, as the present proof does, or through another reason why finitely many programs control all the others.

Three tests for every attempt.
- It must fail for the endless staff, as just said.
- The programs must not be amenable (`gem-hotel-programs-must-be-non-amenable`). So the reason why `f` exists has to use more than the seed.
- One room is not enough. If only `f_T > f_1` is known, there is no contradiction: put the cards `1, ..., N` in a circle and let `f_1(w) = w`, `f_T(w) = w + 1`.

## Attempts
- *Take `f` from the unbeaten list of the present proof.* For cards such a list is a machine: at the card `w` it draws a second card and a label. Three machines can then be used at the same card, and "keep the better one of two draws, hide two switches, and raise the label by one"
  wins with probability `2/3` in place of `5/8`. *The step that breaks:* the errors on the second card are harmless only if no second card is drawn too often. Keeping the better of two draws can double this number, and nothing brings it down again. Products of
  matrices, as in the present proof, do not have this problem, because they treat both sides alike.
- *Lists that are not symmetric.* With the prize `|(sigma u) v*|^2` the game is fair without symmetry, the products `x_I v_1 v_2* v_3` with three factors and eight patterns have honest labels, and the row `a_1 a_2* a_3 a_4*` still gives `3/8`. *The step that breaks:* at the end the new
  list has to be filled up until `sum u* u = 1 = sum u u*`. Without symmetry the two sums differ, and one matrix `y` cannot repair both. *What would revive it:* a list that hardly feels the programs and has two given sums of equal trace that hardly feel them.
- *The same words for matrices.* An earlier version of this page said that they do not lift, since one cannot look at the same vector twice. That was too quick. For independent draws from a list it is true, and there the proof for matrices uses
  rows. For sizes it is not: the sizes of the rooms are commuting matrices, so they can be read off together, and the lemma lifts word for word. See `gem-rooms-of-matrices-draw-lots`.
