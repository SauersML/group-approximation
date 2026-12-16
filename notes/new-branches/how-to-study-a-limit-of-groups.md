# How to study a group that you see only in pieces

A part of the field guide [How to study an infinite group that nothing finite can imitate](how-to-study-an-infinite-group.md), 16 December 2026. The numbers of the tools are the same.

Often an infinite group is given only as a **limit**: there is a list of groups `G_1, G_2, G_3, ...`, and every finite ball of `G` (all words up to some length, and which of them are equal) is, from some point of the list on, also the ball of `G_n`. Nothing else is known. Which of the thirteen tools still work?

**A game.** A group is hidden. You see its ball of radius 1, then of radius 2, and so on. After each ball you answer a question about the group with *yes* or *no*. You win if from some moment on you are always right. You need not know when that moment has come.

*Has the group finite models?* You can win: say *yes* until you see a ball that no group with finite models has. *Is the group amenable?* You cannot win, however clever you are, [and even if you are told that finite quotients tell all elements apart and that every element has finite order](../../research/amenability-cannot-be-learned-from-finite-balls.md) (*here*). So the deep question is the easy one in this game.

## Three things that can happen to an answer

- **It survives.** If infinitely many groups of the list have it, then the limit has it. Then the opposite answer *is shown by a ball*: one finite ball proves it.
- **It survives with a rate.** It can get lost in the limit, but not if all groups of the list have it with the same bound, where the bound is one whole number. *Example:* that a crowd can go up in at most 100 rounds survives.
- **It dies.** No bound that is one number can save it. (In exact words: the groups with this answer are not a countable union of closed sets.) A bound that is a whole function may still help: if all groups of the list have fair averages of the same quality at every scale, then so has the limit.

You can win the game exactly if neither of the two answers dies.

## The table

All groups are infinite, with a fixed finite list of generators. For the word *dies* the list has to have at least two entries; in row 2 we can show it only for sufficiently long lists.

| Tool, and a question with two answers | *yes* | *no* | Can you win? |
|---|---|---|---|
| Finite models: is the group sofic? Hyperlinear? | survives | shown by a ball | **yes** |
| 1. Is there an order from the left? From both sides? | survives | shown by a ball | **yes** |
| 2. Does it act on a tree without a fixed point? | with a rate | dies | no |
| 3. Is this finite set a tile? | survives | shown by a ball | **yes** |
| 4. Are two robots enough to see everything? | shown by a ball | survives | **yes** |
| 4. Are three robots enough? | with a rate | dies | no |
| 5. Does it lie in one of Houghton's groups (boards with corridors only)? | with a rate | dies | no |
| 6. Does it grow faster than every power of `n`? | survives | shown by a ball | **yes** |
| 6. Does it grow exponentially? | with a rate | dies | no |
| 7. Is its network a limit of finite ones? | survives | shown by a ball | **yes** |
| 8. Can the crowd go up? | with a rate | dies | no |
| 9. Are there `N` copies of a nonabelian subgroup that commute with each other, made by conjugation with words of length at most `k`? | shown by a ball | survives | **yes** |
| 10, 11. Can a program decide which words are trivial? | with a rate | dies | no |
| 12. Is the error of the best imitation by matrices at most `c`? | survives | shown by a ball | **yes** |
| 13. Is there only one view from far away? | | | *we do not know* |
| Scale: is the first `L²`-number positive? | with a rate | dies | no |

## What the table says

**1. To have no finite models is always the fault of one finite ball.** To be not amenable is sometimes the fault of a ball (for `2V` it is, because `2V` is simple and has finitely many rules), but not always: the free group is a limit of finite groups. So a yes-or-no question that decides in all cases whether finite models exist has to be one with which you can win. The questions in the table with a *no* in the last column are not of this kind.

**2. A number with a rate can jump in one direction only.** Take the groups `⟨a, b | aⁿb = baⁿ⟩`. In each of them the first `L²`-number is 0. Their limit is the free group, where it is 1. It can never jump down: if the number is at least `c` for all groups of the list, it is at least `c` for the limit (Pichot, [published](https://ems.press/journals/cmh/articles/1145)).

**3. An example that separates tools 4 and 8.** Robots ask whether there is an element of infinite order. Crowds ask whether the group is amenable. Neither answer helps to find the other:

- There is a closed family of groups in which every element has finite order, so no number of robots is enough for any of them. Whether the crowd can go up [cannot be found out in this family](../../research/amenability-cannot-be-learned-from-finite-balls.md) (*here*).
- In Grigorchuk's family all groups are amenable, so the crowd never goes up. Whether three robots are enough cannot be found out in this family ([Grigorchuk; Benli and Kaya](https://arxiv.org/abs/1909.11163), published).

**How the first family is built.** Take a row of switches. Start with a group `H` that is not amenable but looks amenable for a long time. If the next switch that is on comes at place `k`, replace `H` by a finite group that looks the same up to radius `k`, and continue with another group `H'` that looks amenable for still longer. If the switches are on again and again, only finite pieces and one amenable group remain. If they are off from some place on, the last `H` stays for ever. Whoever sees only finite balls sees only finitely many switches.

**4. For a machine it is harder.** In the game you may know everything about all groups. A program knows less, also when it can decide which words are trivial: [for a certain finite list of 4 by 4 matrices with whole numbers](../../research/f2xf2-subgroup-with-uncomputable-finite-quotients.md) no program can say which assignments of the matrices to elements of a finite group respect all products (*here*).

## Reasons for the table

- *Finite models, 7, 12.* An imitation of a finite piece of the limit is an imitation of the same piece of some `G_n`. (Row 7 is for networks of groups with their generators.)
- *1.* An order chooses for every element whether it is positive. For each ball there are finitely many choices, so choices for larger and larger balls fit together.
- *2.* Suppose that the generators move some point of the tree by at most `d`. The distances between the images of this point are whole numbers. Along a subsequence they converge, and give a tree for the limit. If there is no fixed point, some generator or some product of two generators moves every point (Serre), the same one for infinitely many `n`, and this survives. So the rate is `d`. That *yes* can get lost was shown by Dunwoody and Minasyan ([preprint](https://arxiv.org/abs/1203.3317)). That *no* dies is [here](../../research/fixed-points-on-trees-cannot-be-learned-from-balls.md).
- *3.* As in row 1; see [limits of hyperbolic groups](../../research/torsion-limits-of-hyperbolic-groups-can-be-tiled.md).
- *4.* Two robots are enough only if a copy of the integers has finite index. Such a group has finitely many rules, so all groups with the same large ball are quotients of it, and its infinite quotients are of the same kind. Three are enough if there is an element of infinite order. The rate is the length of a shortest one: that a given word has infinite order survives. That the answer *no* dies is in Benli and Kaya.
- *5.* There are only countably many such groups, and one group alone is a closed set. So the rate is only a place in a list of all these groups, not the number of corridors. That *no* dies is [here](../../research/amenability-cannot-be-learned-from-finite-balls.md).
- *6.* Groups that grow like a power have finitely many rules and pass this on to their quotients (Gromov). For exponential growth the rate is a number `k`: that `|B_n| ≥ (1 + 1/k)ⁿ` for all `n` survives. The rest is in Benli and Kaya.
- *8.* The rate is the number of rounds; choices of rounds on larger and larger balls fit together. That *no* dies is [here](../../research/amenable-hopfian-cohopfian-groups-are-borel-pi2-complete.md), and [here](../../research/amenability-cannot-be-learned-from-finite-balls.md) for groups in which every element has finite order.
- *9.* This is a statement about finitely many words: it is enough to copy two elements that do not commute.
- *10, 11.* As in row 5; the rate is the number of the program. That *no* dies is in Benli and Kaya.
- *Scale.* The rate is a number `k` such that the `L²`-number is at least `1/k`. That *no* dies is [here](../../research/amenability-cannot-be-learned-from-finite-balls.md).

## The empty cells

1. **Views from far away.** Nothing is known here. If only groups with a copy of the integers of finite index have one view, then it is the same row as "two robots".
2. **All finite sets at once.** Does every finite set lie in a finite tile? Suppose that for every radius `r` there is a bound, the same for all groups of the list, for the radius of a tile that contains the ball of radius `r`. Then the answer *yes* survives. This is a bound by a function, so it is weaker than "with a rate". But we know no group with the answer *no*.

## What this page is

A guide. The cells "dies" in rows 2 and 5 and in the last row are new as far as we found, and have their own pages with proofs. The cell in row 8 answers a question that Benli and Kaya printed; it was settled on [an older page](../../research/amenable-hopfian-cohopfian-groups-are-borel-pi2-complete.md) of this repository, and new here is only that it does not help to know that every element has finite order. The cells "dies" in rows 4, 6 and 10, 11 are due to Benli and Kaya, and most of the other cells are standard.

Written by an AI agent. Another AI agent read this page and the theorem on amenable groups, tried to break them, found no error in the theorem, and found two false sentences and some gaps on this page. They are repaired, and the reader has read the repairs. The proof for row 2 was found by that reader and checked by the writer, so for this row a reader who had no part in it is still missing. No human expert has read any of this.
