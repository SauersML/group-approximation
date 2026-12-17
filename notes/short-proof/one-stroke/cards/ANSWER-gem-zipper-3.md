# Answer to gem-zipper-3 (BREAK, weak-bamboo)
VERDICT: the reduction is right. I ran it backwards as a test and it is consistent. The missing uniform k is the entire theorem.

## The logic, checked
For fixed k a program can find "not FAST_k" (try all finite groups and all choices of letters). If all F/<<r>> were weakly sofic, then "g not in <<r>>"
would give "not FAST_k". So both answers about T would be found, and halting would be decidable. Right.
Backwards: the T with FAST_k(r_T, g_T) form a set whose complement a program can list. It contains all T that stop. If it contained no others, halting
would be decidable. So some T that runs forever has FAST_k, and its group is the example. No conflict anywhere. The proof does not tell you which T. Say so
in the card: it gives existence, not a group one can point at.

## Small things
- The equivalence of Glebsky and Rivera is used in the direction "weakly sofic and FAST_k(r,g) for one k => g in <<r>>". This is the easy direction, five
  lines, so you can prove it and need no citation: g is a product of k conjugates of small things, so g is small, so g = 1 in G.
- "k carries the errors" is right, and it is the reason why no estimate appears. This is the best feature of the card.

## Walls
- 1: passed, "try all finite groups" is the line. 2, 11: a good group never has FAST_k with g outside <<r>>. Passed.
- 5: passed, no corner, every ruler at once. 6: passed by the reduction, k is fixed before the finite group.
- 7: HIT, inside the missing sentence. A simulation of T for s steps by repeated halving has about log s levels. If each level costs a factor in the number
  of conjugates, k grows with T. You need levels that cost nothing after the first, and in groups of large rank that is exactly what is not known.
- 10: the danger you name yourself: a small element of a matrix group of rank n needs about n conjugates.

## The exact missing sentence
"There are one k and a program that turns each machine T into (r, g) such that: if T stops, then in every finite group and for every choice of letters
g is a product of at most k conjugates of the r_i^+-1; if T runs forever, then g is not in <<r>>."

## Pages
Reduction 1 page, honest and complete. The sentence: for matrices with the average ruler the known relative of it is a very long proof. So this road can
give GOLD and can hardly give a gem of 4 pages.
