# A small agent in a group

*A page with pictures, for readers who have never met a group.*

A **group** is a box of moves with three rules. Two moves, one after the other, are again a move in the box. Every move has an undo, also in the box. And doing nothing counts as a move.
Everything you can do to a Rubik's cube by turning its faces makes such a box, with 43 quintillion moves in it. Ours has no end.

**Our box is called 2V.** Its moves work on two strips of paper that have a beginning but no end, filled with 0s and 1s. A move is a finite list of rules like this one:

> If strip one begins with `101` and strip two with `0`, write `0` in place of the `101` and `11` in place of the `0`. Leave the rest alone.

Here four digits have become three; a rule may write fewer digits than it takes away, or more. But the list must be fair. Whatever is on the strips, exactly one rule fits, and every pair of strips is the result of exactly one rule. So nothing is ever lost, and everything can be undone.

Now let us put somebody in the box: a small agent, that is, somebody who looks, decides and acts.
On this page it takes a step, keeps a diary, makes a plan, copies itself and meets one of the copies. Then it finds a book of rules, reads it, and wonders where it is. What of this is mathematics and what is only story is sorted out at the end.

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

## 3. The agent makes a plan

![Three pictures: the agent scribbles on spare paper, writes down the answer, and takes the scribbles back.](agent-in-a-group/plan.svg)

To plan is to try things out before doing them. For that the agent needs spare paper, and here the box is strict: what has been written cannot be thrown away. Must every plan leave a heap of scribbles behind?

No. A good plan has three parts:

1. **Prepare.** Work it out on spare paper.
2. **Act.** Add the answer where it is wanted.
3. **Undo the preparation.** Take the scribbles back, the last one first.

In the picture four switches work the same lamp, which was off at first, and the paper says which of them have been pressed. Is the lamp on? The agent goes from switch to switch: on, off, off, on. It adds the last of these to the answer. Then it takes back all four. The spare paper is blank again, though nobody has erased anything, and the answer stays.

Every computation that comes to an end can be done in this way, so that nothing remains but the question and the answer ([Bennett, 1973](https://doi.org/10.1147/rd.176.0525)). The agent may think as long as it likes and leave no trace of it.

*Many of us leave out part 3. The result is called a desk.*

Prepare, act, undo the preparation: keep this shape in mind. The next trick is nothing else.

## 4. The agent copies itself: a million agents for 41 commands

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

The whole secret is in step 2; steps 1 and 3 are the preparation and its undo. The agent gets its command once. It works in every room because nobody told it which room it is in.

If you object that any one pair of strips carries just one door number, so that only one agent is awake there, you are right. The move is about all strips at the same time, and seen that way every room is busy. The agents never disturb each other, and it does not matter who goes first. Try to prove that about your open-plan office.

## 5. The agent meets a copy

![Two agents tell each other their notes, three sentences in all, and in the end the notes have changed places.](agent-in-a-group/meet.svg)

Behind their doors the copies never meet. So let us introduce two of them, in one and the same room.

One sits at strip one. The first three digits there are its note. It says them, and the other adds them to its own note, the first three digits of strip two. The other does the same with the two strips exchanged. Each such sentence is a move in 2V. Now it matters who speaks first: after two sentences, one from each, the result depends on who began, unless neither had anything to say (all zeros).

With three sentences something nice happens. The one speaks, then the other, then the first one again, and the two notes have changed places. Nobody needed a third sheet of paper. And after three sentences it no longer matters who began: the result is the same.

*A conversation after which each side holds exactly the other's view. It takes three sentences and no moderator.*

Which of them is the original? Neither. In Section 4 nobody was first: a single command set them all to work.

But is the other one really a copy? That can be found out. Ask it for its list of rules, exchange the strips in it, since it sits the other way round, and put your own beside it. Two lists may look different and still be the same move, but this can always be decided: split the rules of both until their left sides agree, and compare. So "are you me?" is a question with a clear answer, for anybody who has their own list at hand.

Our agent does not. All its life it has followed its rules. It has never seen them.

## 6. The agent finds its rule book

![A rule book whose second page repeats the first; the agent has copied it into its diary and wonders who does everything exactly the way it does.](agent-in-a-group/book.svg)

One day, on blank paper and with an empty diary, the agent writes something long. Then it turns back the pages and reads. It is a list of rules. *If the strips begin like this, write that.* The agent tries one of them. It is right, that is how it is done. It tries another. It tries them all. Then it sees whose rules these are.

This can really happen:

> **There is a move in 2V which, repeated the right number of times on two blank strips, has written down the complete list of its own rules.**

Nobody has put the list there beforehand: blank means zeros all the way. But is it not impossible? The rules must bring about that all these rules are written down. So it seems that the list needs a list inside it, and that one another, and so on for ever.

It does not. The picture shows the way out, first for a rule book in plain words; the list of the move can then be worked out from the book. The book has two pages. Page one is a recipe. Page two is headed "Appendix:" and repeats the text of page one, and that is all; it needs no appendix of its own. Now follow the recipe. Line 1 copies the appendix, without its heading, which gives page one. Line 2 writes "Appendix:" and copies it again, which gives page two. That was the whole book, and now it stands in the diary.

The same text is in the book twice: once to be followed, once to be copied. J. von Neumann described such a plan for machines that build machines like themselves in 1948, five years before the structure of DNA was known. Your cells do it too. They use their DNA as instructions, and before they divide they copy it without asking what it says.

At the start the book is not on the strips. It is built into the agent: its moods know the text and carry it out, line after line. What is new is that it can now read what it has always obeyed.

And line 4, "Do as you like", is meant seriously. Whatever can be computed from a rule book, there is an agent that computes it from its own. This is **Kleene's recursion theorem** of 1938. The list of its move in 2V, for example, can be computed from its rule book. That keeps the promise in the frame.

So what does it do with the book? That depends on its line 4. Here are three agents with three different ones.

**The first passes the mirror test.** Show it any list of rules, and it will tell you whether this is its own move. It writes out its own list and compares, as in Section 5. It needs no mirror.

**The second improves itself.** Suppose the management has a procedure that turns every rule book into a better one. The agent does not wait for that. It writes out its book, works out the improved version, and follows it. One day the management comes and improves this agent too, and all its results stay the same. For every such procedure, however clever, there is an agent whose results it does not change at all; only the way there may be longer or shorter.

**The third asks about its future.** It knows all its rules. Does it also know how things will go on?

![The crystal ball says you will come back, and the agent stays away; it says you will never come back, and the agent goes home.](agent-in-a-group/fortune.svg)

First, how does an agent stop? In a group it cannot. If its move left the strips as they are, the undo would leave them so too, and the agent could never have arrived there from anywhere else. So let us agree that an agent which has finished turns round. It takes back everything it has done, step by step, until the strips are blank as at the start. Then it turns round again and begins anew. An agent that never finishes never comes back.

Now suppose somebody sells a fortune teller: a method that looks at any list of rules and says, without fail and always correctly, whether an agent with these rules, sent out on blank strips, will come back. A method is something that can be carried out by following instructions, so the agent can carry it out by itself. It makes a plan.

1. Write out my own rules.
2. Show them to the fortune teller.
3. If it says "You will come back": write 1 after 1 for ever. If it says "You will never come back": finish, and go home.

Whatever the fortune teller says about this agent, it is wrong. So there is no such fortune teller, and the agent has proved it, by being stubborn. The question in Section 2 is the bigger sister of this one: it was about all strips at once, and to show that it has no method either takes more work.

*It knows exactly what it is. What will become of it, it has to find out by going on. In this it is like everybody else.*

**And then?** The agent that only wanted to read its rule book has finished. So it turns round and takes everything back, page after page, until the paper is blank and the diary is empty. Then, on blank paper and with an empty diary, the agent writes something long.

## 7. The agent looks for its place

![A city at night. With one landmark, three corners look alike; with two, every corner has its name; in a third city the guesses become right, but the box marked sure stays empty.](agent-in-a-group/place.svg)

One day, just after it has read its rule book, the agent looks up. It knows what it is. But where is it?

Let us turn a box of moves into a city. Every move in the box is a corner. A few corners are *landmarks*, and these the agent knows. Otherwise the city looks the same from everywhere. The agent has its own text with it, and a map. It is only not told at which corner it stands. It may ask as many questions as it likes, but only of this kind: "If I combine my corner and the landmarks in this order, each as often as I like, forwards or backwards, does that do nothing?" Can it find out where it is?

- **With one landmark, not everywhere.** The first picture shows the six ways to put a triangle back into its place. The landmark *r* turns it by a third, and *s* turns it over. Three of the six corners give the same answers to all questions. They are mirrors of each other, and an agent that stands at one of them can ask until it is old. This is so in every box in which it sometimes matters who goes first: one landmark is never enough.
- **With enough landmarks, it can be sure.** If every corner can be built from the landmarks, the agent goes through the names one after the other and asks: "Is it this one?" One of them is right. In the second picture two landmarks are enough. For 2V, too, a finite list is enough.
- **In between, it can be right without knowing it.** The third picture shows another city. Its corners are certain rearrangements of all the whole numbers, and it has two landmarks. Here the agent always names the first corner that fits all the answers so far. It may be wrong many times, but at some moment it is right, and then it stays right. But at a corner that cannot be built from the landmarks it can never be sure. However many questions it has asked, there is a look-alike that would have given the same answers.

*What it is, an agent can always be built to know. Where it is depends on the landmarks.*

## 8. No finite machine room holds the box

![A finite machine room full of agents in which nearly nothing moves.](agent-in-a-group/room.svg)

Suppose you want to build 2V. You rent a machine room with *d* states, as many as you like, but finitely many. A state is one complete situation of the room. Each move becomes a reshuffling of the states, or even a rotation in *d* dimensions. The box is endless and the room is not, so we are kind: you are told first which moves will be checked and how strictly, and then you choose the room. Small mistakes are allowed. Only two things are asked: the rules of the box should nearly hold, and different moves should look different.

- **One agent alone: no problem.** One move and as many of its repetitions as you like fit into a finite room, without any mistake. Think of a clock with enough hours. This is true even of the agent with the rule book: seen from the group, its whole life, with every discovery in it, is the ticking of one clock.
- **All moves on a single strip: no problem either.** That smaller box is called V. A [preprint of October 2026](https://arxiv.org/abs/2610.25415) proves that finite rooms imitate it as well as you like. If the agent of Section 1 has only one strip and writes just behind its window, its step is already in V, however clever it is. But V has no photocopier: with any fixed list of moves, the price of 2<sup>m</sup> copies of a move that does anything at all grows at least like 2<sup>m</sup> itself, because every room needs a rule of its own and each command adds only a few.
- **All moves on two strips whose rules write as many digits as they take away, both strips counted together: again no problem.** The agent's step, the diary, the plan, the conversation and the trick with the door number only change digits or push them from one strip to the other. The agent with the rule book can be built so that it does nothing else either. What one strip loses, the other gains. For such moves a big ring of digits with one marked gap will do: strip one runs to the right of the gap, strip two to the left, and as long as nobody looks all the way round, nobody notices that it is a ring. So the photocopier fits into a finite room, without any mistake.
- **All of 2V: impossible.** Pick any move, and any share of the states, however small. In every finite room that, on average over its states, follows the rules of 2V closely enough, that move leaves all but this share of the states where they are, and how close is enough does not depend on the size of the room. (This is our own theorem. A computer has checked a formal version of the proof; a human expert has not yet.)

*A perfectly obedient machine room for 2V stands perfectly still.*

How can one prove such a thing? Take two switches on strip one. One exchanges the beginnings `00` and `01`, the other exchanges `01` and `10`. Start with `01`. Press the first and then the second, and you end at `00`. The other way round, you end at `10`. So it matters who goes first. The proof shows that a finite room which follows the rules closely enough has nearly forgotten this. Its engine is Section 4: switches copied into 2<sup>m</sup> rooms for the price of a few times *m* commands. The rest is real work, and this page leaves it out.

But one thing you can work out yourself: somewhere the proof must use moves that change the number of digits. Otherwise it would also prove that the ring does not exist.

## The moral

Look at what gets copied in that proof: switches. The proof never asks what an agent thinks. And the agent's step fits on the ring, however clever it is, and so does the agent that has read its own rule book. So it is neither cleverness nor self-knowledge that breaks the machine room. Is it the photocopier?

| The box | Copies are cheap | Moves can change the number of digits | Finite rooms |
|---|---|---|---|
| all moves on one strip (V) | no | yes | possible (preprint) |
| moves on two strips that keep the number of digits | yes | no | possible |
| all moves on two strips (2V) | yes | yes | **impossible** (our theorem) |

Changing the number of digits is how you enlarge. The rule "`0110` at the front becomes `0`" takes one narrow room and blows it up to half of the whole square. The other rules on the list must squeeze everything else into the other half.

![A photocopier with a red button marked ENLARGE, a note that says please do not press, and an agent that is about to.](agent-in-a-group/enlarge.svg)

So, in these three boxes at least: a finite machine room can bear a genius. It can bear one that has read its own rule book. It can bear a photocopier. What it cannot bear is 2V: a photocopier with an *enlarge* button.

## What is mathematics here, and what is story

| In the story | In the box |
|---|---|
| The agent thinks. | A finite list with one answer for every window. |
| It remembers. | Digits on strip two, which later steps read. |
| It makes a plan. | A preparation, an action, and the undo of the preparation. |
| It copies itself. | One move at work behind 2<sup>m</sup> door numbers, for 2*m* + 1 commands. |
| It meets a copy. | Two moves *A* and *B*. First *A* and then *B* is not the same as first *B* and then *A*; but *A*, *B*, *A* is the same as *B*, *A*, *B*. |
| It finds its rule book. | A move which, repeated the right number of times on blank strips, has written down its own list. |
| It is stubborn. | A proof that a certain question has no method. |
| It looks for its place. | Questions about an unknown move: does this combination of it and the landmarks do nothing? |
| It is astonished, it wants something, it sees who it is. | Only story. |

The right column is true without the left one. The theorem says that an agent can get hold of its own rules and compute with them. Whether there is somebody at home who notices, no theorem on this page says.

---

**What is known, and from where.**
- Two lists of rules that always give the same result count as one move.
- That a step which adds its answer can be undone is the usual trick of reversible computing. The diary move and the trick with the door number are checked by following one pair of strips through them; the credits for the forerunners of Lemma 4 are in our paper.
- The table in "The moral" compares three boxes. It is not a law about all boxes. A short search did not find the three side by side in print.
- The conversation in Section 5 is an old programmers' trick for exchanging two numbers without a third place to put one.
- Section 6 is put together from known pieces. Every computation can be carried out by a machine with a single tape in which two different situations never become the same (after C. H. Bennett, *Logical reversibility of computation*, IBM J. Res. Dev. 17, 1973), and one can arrange that no situation leads to its starting situation: going forwards it never returns there, and going backwards it can go no further than that. Give this machine a direction as well, forwards or backwards; where it cannot go on, it changes direction and nothing else. Now every situation has exactly one next and exactly one previous situation. Write mood, direction and letters as groups of digits of a fixed length, so that the start on a blank tape is two strips of zeros: then one step is one move in 2V, which only changes digits or pushes them from strip to strip. (Groups of digits that stand for no mood are left alone; those that stand for no letter count as letters without a rule.) A computer can work out the list of this move from the program. So the recursion theorem gives a program that writes down the list of its own move, in the letters of the machine. The theorem is due to S. C. Kleene (*On notation for ordinal numbers*, J. Symbolic Logic 3, 1938); the form with the management is H. Rogers' (1967), and "results" means there: what it writes for which paper. The stubborn agent is the usual proof that no method decides whether a program ever finishes.
- Section 7 is [proved in this repository](../research/agents-in-groups-know-their-text-but-not-their-place.md), for boxes in which every move is made from finitely many and in which one can always decide whether a combination does nothing; that is the map. A second AI agent has read the proofs. That finitely many moves are enough to make all of 2V is due to M. Brin.
- That copies are expensive on one strip: written as short as possible, the list of rules for two moves in a row is at most as long as the two lists together.
- That moves which keep the number of digits fit into finite rooms: each of them looks only at a fixed number of digits near the gap, changes them and shifts the gap a little. On a ring that is long enough, any finite list of such moves therefore obeys exactly the same rules as on the endless strips, and different moves stay different. None of this is new. The group is that of the reversible Turing machines with two symbols and a single state (no moods at all), which may look at several digits at once. S. Barbieri, J. Kari and V. Salo proved that it is *LEF*, locally embeddable into finite groups ([arXiv:1603.08715](https://arxiv.org/abs/1603.08715), Theorem 6). That the question whether a move ever comes back has no general method there either follows from Theorem 1.2 of their [arXiv:2303.17270](https://arxiv.org/abs/2303.17270), which is about a part of this group.
- The undecidability is due to J. Belk and C. Bleak, *Some undecidability results for asynchronous transducers and the Brin-Thompson group 2V* ([arXiv:1405.0982](https://arxiv.org/abs/1405.0982), Theorems 1.1 and 4.2), and rests on a theorem of J. Kari and N. Ollinger (2008).
- That finite rooms imitate V is a theorem in a preprint by M. Chaudkhari, K. Juschenko and K. Muliarchyk ([arXiv:2610.25415](https://arxiv.org/abs/2610.25415)). In the language of the subject: V is *sofic*.
- That no finite room imitates 2V is [proved in this repository](../research/brin-2v-trivial-maps-to-matrix-ideal-quotients.md), and Lean, a program that checks proofs, has checked a formal version. In the language of the subject: 2V is not sofic and not hyperlinear. "Closely enough" means: up to a small share of the states. The rotations may even be unitary matrices, which use complex numbers; for rotations everything is meant on average.
- For boxes with many strips in place of two, others have proved the same: R. Sauer and E. Schesler, with an appendix by F. Fournier-Facio ([arXiv:2610.09524](https://arxiv.org/abs/2610.09524), Theorem 1.4).
- This page and our proofs were written and read by AI agents. No human expert has reviewed them.
