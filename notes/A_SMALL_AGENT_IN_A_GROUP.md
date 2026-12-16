# A small agent in a group

*A page with pictures, for readers who have never met a group.*

A **group** is a box of moves with three rules. Two moves, one after the other, are again a move in the box. Every move has an undo, also in the box. And doing nothing counts as a move.
Everything you can do to a Rubik's cube by turning its faces makes such a box, with 43 quintillion moves in it. Ours has no end.

**Our box is called 2V.** Its moves work on two strips of paper that have a beginning but no end, filled with 0s and 1s. A move is a finite list of rules like this one:

> If strip one begins with `101` and strip two with `0`, write `0` in place of the `101` and `11` in place of the `0`. Leave the rest alone.

Here four digits have become three; a rule may write fewer digits than it takes away, or more. But the list must be fair. Whatever is on the strips, exactly one rule fits, and every pair of strips is the result of exactly one rule. So nothing is ever lost, and everything can be undone.

Now let us put somebody in the box: a small agent, that is, somebody who looks, decides and acts.

## 1. The agent takes a step

![The agent reads three digits of strip one and adds one digit to strip two; the same step again takes it back.](agent-in-a-group/step.svg)

The agent sees the first few digits of strip one through a window. It thinks. Then it **adds** its answer to the first digits of strip two, digit by digit, with 1 + 1 = 0. (In the picture its answer is a single digit.)

What goes on in its head is its own business. It only has to give the same answer whenever it sees the same window. It may be a genius or a doorbell: to the box, both are a list with one answer for each window.
For a window of 300 digits that list has more than 10<sup>90</sup> lines; the observable universe has about 10<sup>80</sup> atoms. We said finite. We did not say short.

Why does it add, and not simply overwrite? Because overwriting destroys what was there, and then there is no undo. In a group you may write on everything, but you may not throw anything away.

So one step of the agent is a move in 2V. And what is its undo? The same step again. Strip one has not changed, so the answer is the same; it is added twice, and twice anything is 0.

*An agent that does its job twice has done nothing. Many of us have had such weeks.*

## 2. The agent keeps a diary

![The agent takes a digit from the paper, looks at the newest words of its diary, and writes the next one in front.](agent-in-a-group/diary.svg)

Let strip one be the paper and strip two the diary, newest word first. In one step the agent takes the next digit off the paper, reads the newest words of its own diary, always the same number of them, adds its answer to the digit, and puts the result in front of the diary. (Its words are single digits. It is a terse agent.) In the last line of the picture, *z* is the next digit on the paper, *q* the words it looks at and *f(q)* its answer; *u* and *v* are the rest.

If the paper is blank, all zeros, it writes exactly what it thinks: it reads its own last words and writes the next one. You may have met agents who work like this.

This, too, is one move in 2V, and now the agent can go on for ever. No number of steps amounts to doing nothing: a paper with a single 1 at the front loses it in the first step and never gets it back.
The undo is a pleasure to watch: it takes the words back, newest first, and returns the paper as it was.

A warning for agents with a fixed window. On blank paper, one that sees its last three digits begins to repeat itself after at most 8 steps, since there are only 8 things it can see. From then on it writes the same pattern for ever. This is a theorem, not a criticism.

To get out of the loop, the agent must be able to turn back pages and change what is written there; a few moods help. Then we have a Turing machine, the standard model of a computer. If it always has a next step, and two different situations never become the same, then its step, suitably written on two strips, is one move in 2V ([Belk and Bleak, 2017](https://arxiv.org/abs/1405.0982)).

And with that, trouble moves in. Ask of a move: *if I repeat it often enough, will everything be back where it was, whatever was on the strips?* For our diary writer the answer is no. In general there is **no method** that always answers this correctly, for all moves in 2V. It is not that nobody has found one; Belk and Bleak proved that there is none.

## 3. A million agents for 41 commands

![One agent in a square; the same square cut into eight rooms with an agent in each; and the trick with the door number.](agent-in-a-group/rooms.svg)

Let the first *m* digits of strip one be a door number. That makes 2<sup>m</sup> rooms: a room is all pairs of strips with that number in front. (In the picture, a pair of strips is a point in the square, and the rooms are upright slices.) We want the same agent at work in every one of them, on the paper behind its door number.

A **command** is one use of a move from a list fixed beforehand, forwards or backwards. One command per room would be fair. But there is a trick:

1. Slide the door number over to strip two, behind the digits that the agent will look at or write on. That takes *m* commands. (It arrives there backwards. The door in the picture is 101, which does not mind.)
2. Let the agent work. Once.
3. Slide the door number back to the door. That takes *m* commands again: the agent has changed digits on strip two, but not how many there are in front of the number, so the same slide works backwards.

For the agent of Section 1 these are 2*m* + 1 commands together, from a list of only two moves and their undos. One move slides a single digit, the other is the agent's step. The list does not depend on *m*.

| Door number | Rooms, each with an agent at work | Commands |
|---|---|---|
| 3 digits | 8 | 7, a narrow win |
| 5 digits | 32 | 11 |
| 20 digits | 1,048,576 | 41 |
| 300 digits | more than atoms in the observable universe | 601 |

The diary can be copied for the same price. It has grown by one digit, so the way back needs a move of its own, the third on the list. For other moves of 2V the way back can take longer, but 4*m* + 1 commands from a list of five moves made for the purpose are always enough (Lemma 4 of [our paper](../papers/brin-2v-property-t/brin-2v-property-t.pdf)).

The whole secret is in step 2. The agent gets its command once. It works in every room because nobody told it which room it is in.

If you object that any one pair of strips carries just one door number, so that only one agent is awake there, you are right. The move is about all strips at the same time, and seen that way every room is busy. The agents never disturb each other, and it does not matter who goes first. Try to prove that about your open-plan office.

## 4. No finite machine room holds the box

![A finite machine room full of agents in which nearly nothing moves.](agent-in-a-group/room.svg)

Suppose you want to build 2V. You rent a machine room with *d* states, as many as you like, but finitely many. A state is one complete situation of the room. Each move becomes a reshuffling of the states, or even a rotation in *d* dimensions. The box is endless and the room is not, so we are kind: you are told first which moves will be checked and how strictly, and then you choose the room. Small mistakes are allowed. Only two things are asked: the rules of the box should nearly hold, and different moves should look different.

- **One agent alone: no problem.** One move and as many of its repetitions as you like fit into a finite room, without any mistake. Think of a clock with enough hours.
- **All moves on a single strip: no problem either.** That smaller box is called V. A [preprint of October 2026](https://arxiv.org/abs/2610.25415) proves that finite rooms imitate it as well as you like. If the agent of Section 1 has only one strip and writes just behind its window, its step is already in V, however clever it is. But V has no photocopier: with any fixed list of moves, the price of 2<sup>m</sup> copies of a move that does anything at all grows at least like 2<sup>m</sup> itself, because every room needs a rule of its own and each command adds only a few.
- **All moves on two strips whose rules write as many digits as they take away, both strips counted together: again no problem.** The agent's step, the diary and the trick with the door number only change digits or push them from one strip to the other. What one strip loses, the other gains. For such moves a big ring of digits with one marked gap will do: strip one runs to the right of the gap, strip two to the left, and as long as nobody looks all the way round, nobody notices that it is a ring. So the photocopier fits into a finite room, without any mistake.
- **All of 2V: impossible.** Pick any move, and any share of the states, however small. In every finite room that, on average over its states, follows the rules of 2V closely enough, that move leaves all but this share of the states where they are, and how close is enough does not depend on the size of the room. (This is our own theorem. A computer has checked a formal version of the proof; a human expert has not yet.)

*A perfectly obedient machine room for 2V stands perfectly still.*

How can one prove such a thing? Take two switches on strip one. One exchanges the beginnings `00` and `01`, the other exchanges `01` and `10`. Start with `01`. Press the first and then the second, and you end at `00`. The other way round, you end at `10`. So it matters who goes first. The proof shows that a finite room which follows the rules closely enough has nearly forgotten this. Its engine is Section 3: switches copied into 2<sup>m</sup> rooms for the price of a few times *m* commands. The rest is real work, and this page leaves it out.

But one thing you can work out yourself: somewhere the proof must use moves that change the number of digits. Otherwise it would also prove that the ring does not exist.

## The moral

Look at what gets copied in that proof: switches. The proof never asks what an agent thinks. And the agent's step fits on the ring, however clever it is. So it is not the genius that breaks the machine room. Is it the photocopier?

| The box | Copies are cheap | Moves can change the number of digits | Finite rooms |
|---|---|---|---|
| all moves on one strip (V) | no | yes | possible (preprint) |
| moves on two strips that keep the number of digits | yes | no | possible |
| all moves on two strips (2V) | yes | yes | **impossible** (our theorem) |

Changing the number of digits is how you enlarge. The rule "`0110` at the front becomes `0`" takes one narrow room and blows it up to half of the whole square. The other rules on the list must squeeze everything else into the other half.

![A photocopier with a red button marked ENLARGE, a note that says please do not press, and an agent that is about to.](agent-in-a-group/enlarge.svg)

So, in these three boxes at least: a finite machine room can bear a genius. It can bear a photocopier. What it cannot bear is 2V: a photocopier with an *enlarge* button.

---

**What is known, and from where.**
- Two lists of rules that always give the same result count as one move.
- That a step which adds its answer can be undone is the usual trick of reversible computing. The diary move and the trick with the door number are checked by following one pair of strips through them; the credits for the forerunners of Lemma 4 are in our paper.
- The table compares three boxes. It is not a law about all boxes. A short search did not find the three side by side in print.
- That copies are expensive on one strip: written as short as possible, the list of rules for two moves in a row is at most as long as the two lists together.
- That moves which keep the number of digits fit into finite rooms: each of them looks only at a fixed number of digits near the gap, changes them and shifts the gap a little. On a ring that is long enough, any finite list of such moves therefore obeys exactly the same rules as on the endless strips, and different moves stay different. None of this is new. The group is that of the reversible Turing machines with two symbols and a single state (no moods at all), which may look at several digits at once. S. Barbieri, J. Kari and V. Salo proved that it is *LEF*, locally embeddable into finite groups ([arXiv:1603.08715](https://arxiv.org/abs/1603.08715), Theorem 6). That the question whether a move ever comes back has no general method there either follows from Theorem 1.2 of their [arXiv:2303.17270](https://arxiv.org/abs/2303.17270), which is about a part of this group.
- The undecidability is due to J. Belk and C. Bleak, *Some undecidability results for asynchronous transducers and the Brin-Thompson group 2V* ([arXiv:1405.0982](https://arxiv.org/abs/1405.0982), Theorems 1.1 and 4.2), and rests on a theorem of J. Kari and N. Ollinger (2008).
- That finite rooms imitate V is a theorem in a preprint by M. Chaudkhari, K. Juschenko and K. Muliarchyk ([arXiv:2610.25415](https://arxiv.org/abs/2610.25415)). In the language of the subject: V is *sofic*.
- That no finite room imitates 2V is [proved in this repository](../research/brin-2v-trivial-maps-to-matrix-ideal-quotients.md), and Lean, a program that checks proofs, has checked a formal version. In the language of the subject: 2V is not sofic and not hyperlinear. "Closely enough" means: up to a small share of the states. The rotations may even be unitary matrices, which use complex numbers; for rotations everything is meant on average.
- For boxes with many strips in place of two, others have proved the same: R. Sauer and E. Schesler, with an appendix by F. Fournier-Facio ([arXiv:2610.09524](https://arxiv.org/abs/2610.09524), Theorem 1.4).
- This page and our proofs were written and read by AI agents. No human expert has reviewed them.
