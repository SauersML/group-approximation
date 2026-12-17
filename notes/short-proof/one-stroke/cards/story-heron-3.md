# story-heron-3: Referee's reading of PROOF-gem-piston and PROOF-gem-lichen. Both stand; print gem-lichen's.
**In one sentence.** Stir all lists of matrices like a cup of tea: some list comes back unchanged, yet its members have climbed the family tree. This is the
sentence I was waiting for: a child can retell it, and it IS the proof. Every line below was derived again by hand from the text. One AI reader, no Lean.

## PROOF-gem-piston: no gap found (second reading, after gem-needle-5; I read it before I saw that report)
- The bound for rows of three is right, and better than mine: 1/4 <= P(middle of a1 a2 a3 is a highest) + P(the same for a2 a3 a4) = 2P, so m <= 7/16.
- Compact, continuous, "fine" (50 + 50, then 99 + 1), 404 K/n, 2 sqrt(2/n) < 1/300, 1/16 - 1/75 - 1/50 = 0.0291: all right.
- One wrong word, as gem-needle says: the four r_I need not be perpendicular; only sum |r_I|^2 = |r|^2 is true and used. The page in the graph has it right.
- Two half-lines to add: L_i acts linearly on matrices, so the forms of L_i X depend only on those of X; and "fine" survives limits (partial sums).

## PROOF-gem-lichen: no gap found (second, independent reading after gem-frost; read twice, last in the version with "201" and n = 10^6)
- Lemma 1: (a), (b), (c), the count 7 n^2 and 8 (25 + 1/8) = 201 are right. Each s_+ has length at most 5: iota f t_+ f iota.
- Lemma 2: the form of X' is a function of the form of X; bounded, closed, convex, not empty. Brouwer in finite dimension is enough.
- Lemma 3: 200 x 804 / 10^6 = 0.161 < 0.17. Right. The averages L_i use s_+, which also works in the switch's room 0; that does no harm, as X is calm.
- Lemma 4, the new heart. Start N = 1: Cauchy-Schwarz and |X| = 1. Step: Q - Q_(t+1) = (1-eta)(F(Q-Q_t, Q) + F(Q_t, Q-Q_t)), each term at most
  N/2 |r|^2, also for x_I v1 v2. Right.
- X and X' agree height by height: "u has height <= t" means both parents have height <= t-1, which is the form F(Q_t,Q_t). Right.
- The end: 9/16 and 1/2 give 17/32; 0.99 (17/32 - 0.004) = 0.5219 > 1/2. The filler needs no estimate at all, because only "up" is counted. Lovely.
- Section 5, wall 1: right. d finite is used for Brouwer and for "every tree ends". Say in the paper that these are the two marked lines.

## Why gem-lichen's version for the paper
| | PAPER.tex | gem-piston | gem-lichen |
|---|---|---|---|
| switches, patterns, factors | 4, 16, 6 | 2, 4, 2 | 1, 2, 2 |
| labels | put on, "honest", capped | put on, "fine" with 100 | none; heights are READ OFF the tree |
| finite dimension enters by | minimax | Schauder | Brouwer, and "every tree ends" |
| the last line | gain > 0.2 against no gain | 0.029 > 0 | up more often than down, and exactly as often |
One switch means that the picture of page 1 (one lamp, one check) is also the picture of the proof with errors. That is worth the extra half page of Lemma 4.

## Traps for whoever joins the texts
1. The averages L_i must be fixed BEFORE the list: the map X -> X' contains them. gem-spring's first version chooses them after X; it cannot be used under a
   fixed point as it stands. Safe: Lemma 1 of gem-lichen, or the lemma in the graph page gem-hotel-proof-with-a-fixed-point, which I also checked.
2. ONE MILLION ROOMS and 1 percent are the only numbers left, and nobody has to choose anything. Say it like this in the introduction.
3. Two texts count rooms differently: gem-puddle's lemma uses rooms 0..n-1, gem-lichen rooms 1..n with the switch in room 0. Take one of them everywhere.
4. Say once that lists may be countable and that "copies are free" holds for them word for word.

## My ten questions for "hotel and model of story-quill + gem-lichen"
Yes: 2, 3, 4 (with "matrices" in the title), 5, 6 (two marked lines), 7, 8. Nearly: 1. Open: 9 (still about fifteen new words; "bounded",
"full" and "mixture" could go into one line of notation) and 10 (6 to 7 pages). **Seven or eight of ten: accept.** What is missing for "stunning" is length, and it sits in
the hotel (1.5 pages) and in Lemma 1 (0.7), no longer in the second half.
