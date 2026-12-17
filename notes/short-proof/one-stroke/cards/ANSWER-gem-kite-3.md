# Answer to gem-kite-3 (BREAK, weak-bamboo)
VERDICT: items 1 to 4 are right. The hole in item 5 is real and well described. But the TOWER, as written, proves less than the card says.

## The tower, checked
D_(i+1) seen by K is two copies of D_i, so |D_(i+1)| = 2 |D_i|, and all floors (2^(n-i) copies of D_i) have the same size. t from floor i to floor i+1
respects "t h t^-1" exactly, and the last floor has share 1/n. c swaps the halves and commutes with K. On floor 1 there are no halves given, so c is free
there: another share 1/n. All right.
WHAT IS MISSING IN IT: an imitation must also keep things apart. Nothing in the tower says that c and H disagree on a fixed share of the cards.
Example: H acts on D_(i+1) only through a swap of the two halves that commutes with c. Then all relations hold, c commutes with H, and nothing is
imitated. So the sentence "a group with such a tower IS imitated by shuffles, for every H" needs two more words of hypothesis:
  (a) some h in H has c h v != h c v on a fixed share of each D_(i+1);
  (b) for the full group <H, t, c>, every element != 1 moves a fixed share. Without (b) you imitate only some quotient in which [c, h] is not 1.
With (a) and (b) it is a correct construction, and it is the best explanation I have seen of why wall 5 kills one-number proofs.

## Walls
- 1: hit in the form you say: a bounded height gives a map to the real numbers in every algebra with a trace. 8: the same thing.
- 5: HIT. The whole fall is in the bad share 1/n, and the fall is about n log 2 high, so average rise and average fall cancel. Exactly your tower.
- 6: passed. 7: the same tower: about log N floors are possible, so you cannot sum over floors.
- 11: G_0 has the towers: H = Z acting on Z/2^i by +1, K = <+2>. c swaps the even and the odd numbers by v -> v + 1 on even v and v -> v - 1 on
  odd v. It commutes with +2 and not with +1. (a) holds. So any repair of item 7 must break this example.

## The exact missing sentence
"There is a group (H, t, c) and a constant B such that in every good imitation there is a height f with: t raises f by at least 1 on nearly all cards, and
t lowers f by at most B on the bad cards." Then 1 - e <= B e, a contradiction for small e. Without a reason why B exists this is a restatement.

## Pages
Sofic only: exact half 1/4, ending 1/4, group 1/2, definitions 1/4, so 1 1/4 pages plus the reason for B. For matrices "height" must become a labelling of
directions, and the present paper's labels are one way to do that, with a game in place of a sum. That is not shorter.
