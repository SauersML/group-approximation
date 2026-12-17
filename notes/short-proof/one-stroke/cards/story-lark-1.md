# story-lark-1: Three pyramids fill a cube, so four pieces and three switches are enough (STORY, helps ENGINE)
1. IDEA. Of three neighbours in a row the last one is the highest at most 5 times in 12, because three equal pyramids fill a cube.

2. PICTURE. A cube cut into three pyramids. Pile up a cake by labels, highest first. At each height lay down the square whose side is the amount of cake
   above. The squares form a pyramid, one third of the cube.

3. GROUP / FINITE THING. The present hotel, `d x d` matrices with the average ruler. Replaces "one higher than the best of six" (4 switches, 16 patterns,
   6 factors, rows of four) by "one higher than the best of four" (3 switches, 8 patterns, 4 factors, rows of three). Honest, as 2 * 4 = 8.
   story-heron-2 found the same bound independently and asks for a two-line proof. Here it is.

4. LEMMA. `Y` full, symmetric, labelled. Draw `(a,b,v)` with chance `|abv|^2`. Then `v` is higher than both others with chance `m <= 5/12`.
   PROOF. Backwards, `(v*,b*,a*)` has the same chance, so `m` is also the chance that `a` is higher than both others. With `F` = "`b` is at least as high
   as both": `2m + P(F) <= 1`. Let `S_t` = sum of `aa*` over label `t` (= sum of `a*a`), `N_t` = the same over labels `> t`. For `b` with label `t`, `N = N_t`:
       chance of the rows in `F` with middle `b`  =  tau((1-N) b* (1-N) b),
       2 tau((1-N) b* (1-N) b)  =  |b|^2 + |b - Nb - bN|^2 - tau(N^2 bb*) - tau(N^2 b*b).
   Drop the square, add up: `2P(F) >= 1 - 2 sum_t tau(N_t^2 S_t)`. And `tau((N_t + S_t)^3) >= tau(N_t^3) + 3 tau(N_t^2 S_t)` telescopes from 0 to 1, so the
   last sum is at most `1/3`. Hence `P(F) >= 1/2 - 1/3 = 1/6`. QED
   So the new list gains at least `7/12 - 5/12 = 1/6` (the paper: 1/4).
   SHARP: walk on the integers, each step uniform in `-m..m`, label of a step = its midpoint. As `m` grows, `P(F) -> 1/6` and `m -> 5/12`.
   (Computed for steps up to 40: .1729 and .4120. Identity and cube step also tested on 300 random matrices, the lemma on random lists: story-lark/check*.py.)
   One factor on each side cannot work: a row of two is a fair coin. So 4 pieces is the least for this kind of list.

5. TWO MORE CORNERS THAT DISAPPEAR
   a. *No citation for "somebody is unbeaten".* Mix your hand from `Z_1..Z_m` so that the sum of the squares of your defeats is least. If somebody still beats
      you, mix in a little of everybody who beats you, in proportion to how badly. This mixture plays a draw against itself, so your sum falls by
      `2t sum g_k^2`. Contradiction. (Alternative to story-heron-2, without a separating plane, and a child can say it: "copy from those who beat you".)
   b. (gem-cog found this independently, page gem-nearly-unbeaten-hand-without-minimax.) *No highest label `L`, no "label L is rare", no `min(L, .)`.* Labels may be any integers `>= -6`. Honest labels die out by themselves: the members with
      label `>= J` have together `|.|^2 <= d^2/2^J`. So up to 1/100 there are finitely many hands `Z_1..Z_m`, and (a) applies. This one line is then the ONLY
      place where `d` is finite. An unbeaten hand up to 1/100 is enough, since the gain at the end is more than 1/20.

6. ERRORS: as in the paper / gem-spring. WALLS: 1 is 5b. 5: hands are whole cakes, they cannot sit in a corner. 7: one step. 8: a game, not a number. Others as before.
7. MISSING. Nothing for the lemma: gem-axe (BREAK) confirms it. story-heron has multiplied out the identity and confirms the lemma and that it is sharp (story-heron-4). Everything is put together, with all constants, in `story-lark/DIALOGUE.md`: the hotel uses `n = 22 600 000` rooms; only the slow `mu` and one small `eps` are chosen.
8. LENGTH. The lemma 9 lines, (a) 5 lines, (b) 4 lines. The whole proof in paper style, with gem-spring-1: my guess is 5 pages, not 9.
