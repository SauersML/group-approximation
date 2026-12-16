# The rules of the square: one new kind of story is enough

**One minute with paper.** Take a square sheet. Tear it into a left and a right half, then tear each half into a lower and an upper part. Now take another sheet and begin the other way: first a lower and an upper half, then left and right. Both times you hold the same four quarters. This is a rule of the square that a ribbon does not have, since a ribbon can be torn in one direction only. On the ribbon two kinds of small closed walks were enough to contract every closed walk: there-and-back, and the square. This page shows that **for the square one new kind, the one you just made, is enough besides these two. So all rules between moves of the square follow from finitely many, and again stories with at most eight pieces suffice.**

In other words: Brin's group 2*V* is *finitely presented*. This is a theorem of Brin from 2005, and nothing on this page is claimed to be new. You need [The rules of the ribbon](rules-of-the-ribbon.md), whose proof we follow step by step, and from [Ribbon and square](ribbon-and-square.md) the rooms, cuts and moves of the square and the fact that cuts come from halving.

![Left: a sheet with four quarters a, b, c, d can be made by joining in two ways, first side by side or first one on the other; the two ways form a closed walk with six steps, the cross. Right: the way around a peak: the cross at the top is pushed down to a second cross, in which two other sheets r have been joined](rules-of-the-square.svg)

## 1. Sheets and covers

A point of the square is a pair `(x, y)` of endless strings of digits. A room `[p, q]` consists of the points `(p x, q y)`. A **sheet** is a map from the square to itself of the form

    c(x, y) = g(p x, q y),        with a move g and a room [p, q].

A **cover** is a set of sheets

    X = { g on R_1, g on R_2, ..., g on R_n }        with a move g and a cut R_1, ..., R_n,

where `g on [p, q]` stands for the sheet written above. The new thing is that each sheet has two pairs of halves:

- in direction *x*: `c(0x, y)`, the left half, and `c(1x, y)`, the right half;
- in direction *y*: `c(x, 0y)`, the lower half, and `c(x, 1y)`, the upper half.

So there are two ways to **tear** a sheet. And there are two ways to **join** two different sheets `c`, `d`, in this order: side by side (direction *x*) or one on the other (direction *y*). The result is the sheet `e` with

    e(0x, y) = c(x, y),  e(1x, y) = d(x, y)        or        e(x, 0y) = c(x, y),  e(x, 1y) = d(x, y).

*Both give covers again.* For tearing, halve the room. For joining `g on R_1` and `g on R_2`, take any cut `Q_2, ..., Q_n` with one room less and halve `Q_2` in the direction of the join. Let `h` be the move that carries the first half of `Q_2` to `R_1`, the second half to `R_2`, and `Q_k` to `R_k` for `k = 3, ..., n`, each in one row. Then `g h` with the cut `Q_2, ..., Q_n` gives the new cover.

The four remarks of the ribbon stay true. The covers with one sheet are the elements of 2*V*; we write `{g}`. The group moves the covers, `f {g} = {f g}`, and steps go to steps. From a cover with `n` sheets one comes to a cover with one sheet by `n - 1` joins. And there are only finitely many steps from it: `2n` ways to tear and `2n(n-1)` ways to join.

*Example.* Tear `{1}` in direction *x* and join the two halves, in the same order, in direction *y*. The new sheet `e` has `e(x, iy) = (ix, y)`. This is the inverse of the baker's move, after only two steps.

## 2. The cross

Walks, their height and closed walks are as before. We have three sorts of small closed walks: *there and back*, the *square* (two steps at different sheets, in both orders), and a new one.

**The cross.** Let `a, b, c, d` be four different sheets of a cover `X`. Let `e` be the sheet that has them as its quarters:

    e(0x, 0y) = a(x, y),   e(1x, 0y) = b(x, y),   e(0x, 1y) = c(x, y),   e(1x, 1y) = d(x, y).

One can make `e` in two ways: join `a, b` and `c, d` in direction *x*, and then the two results in direction *y*; or join `a, c` and `b, d` in direction *y*, and then the two results in direction *x*. Go down from `X` in the first way, and up again in the second way backwards. This is a closed walk with six steps. If `X` has `n` sheets, the six covers have `n`, `n-1`, `n-2`, `n-3`, `n-2`, `n-1` sheets. So a cross has exactly one highest corner, like a square.

From now on, *a closed walk can be contracted* means: one comes from it to the walk that stands still by putting in and taking out there-and-backs, squares and crosses, at any place, in either direction, and starting from any corner, as before. *Within height `n`* and *equal up to small walks* are meant in the same way.

**Lemma 1 (over the top).** *Each closed walk can be contracted, if we allow any height.*

*Proof.* We need one remark. *Let `P_1, ..., P_m` be a cut and `R` a room. Then those of the intersections of `P_k` and `R` that are not empty form a cut of `R`, and it arises from `R` by halving.* Indeed, two rooms `[p, q]` and `[p', q']` meet only if one of `p`, `p'` begins with the other and one of `q`, `q'` begins with the other, and then they meet in the room of the longer words. So we have a cut of `R`. A room looks like the whole square, and there cuts come from halving.

(a) *Two covers `X` and `Y` have a common finer cover.* (Finer means: it arises by tearing.) Let `X` be given by `g` and the cut `R_i`, and `Y` by `h` and the cut `Q_j`. Take a table of the move `h^(-1) g`; it carries rooms `P_k` to rooms `P'_k`, so that `g on P_k` is the same sheet as `h on P'_k`. By the remark we can halve each `P_k` until each piece lies in one `R_i`; halve `P'_k` in the same way. Then halve each `P'_k` until each piece lies in one `Q_j`, and halve `P_k` in the same way. Now let `W` be the cover of all `g on P_k`. The `P_k` in one `R_i` form a cut of `R_i`, which arises by halving. So `W` is finer than `X`, and in the same way it is finer than `Y`. Repeating this, one finds a cover finer than finitely many given ones.

(b) *Two ways up from `X` to `W`, only by tearing, are equal up to small walks.* Both have the same number of steps, since each step adds one sheet. We use induction on this number. If it is 0, there is nothing to show. Let the second way begin with tearing the sheet `s`. As `s` is not in `W`, the first way also tears `s` at some time, and the tears before are at other sheets and not at parts of `s`. By squares we move the tear of `s` to the first place of the first way. *If both ways now tear `s` in the same direction,* they begin with the same step, and the rest is shorter.

*If they tear it in different directions,* say the first way in direction *x* and the second in direction *y*, let `s` be `g on R`. Tearing halves rooms, so `W` consists of sheets `g on P_k` for a cut `P_1, ..., P_m`. By the first way each `P_k` in `R` lies in the left or in the right half of `R`, by the second way it lies in the lower or in the upper half. So it lies in one of the four quarters. By the remark the cut of each quarter arises by halving, and so does the cut of each other room of `X`. Hence there is a way up `U` from `X_4` to `W`, where `X_4` is `X` with `s` torn into its four quarters. Let `X_x` be `X` with `s` torn in direction *x*, and `X_y` the same for *y*. There are two ways up from `X_x` to `W`: the rest of the first way, and over `X_4` and along `U`. Both have one step less than the ways we started with, since `X_x` has one sheet more than `X`. By induction they are equal up to small walks. The same holds in direction *y*. So the first way is equal to "`X`, `X_x`, ..., `X_4`, then `U`", and the second way to "`X`, `X_y`, ..., `X_4`, then `U`". The two ways from `X` to `X_4` differ by a cross.

(c) Now the closed walk is contracted exactly as on the ribbon: go up from each of its covers to a common finer cover `W`; neighbouring ways up are equal by (b), and everything cancels. QED

## 3. Around the peaks

A *pair* is now an ordered pair of different sheets **together with a direction**. For a pair `p` we write `X/p` for the cover after this join. Two pairs are *far apart* if they have no sheet in common. (So the same two sheets with two directions are not far apart.) Chains and peaks are as before.

**Lemma 2.** *Let `n >= 9`. (a) Each two pairs are joined by a chain. (b) Each closed chain can be contracted by there-and-backs and triangles of three pairs that are far apart from each other.*

The proof on the page of the ribbon only counts sheets, and it never asks how two sheets are joined. So it holds word for word. (The new pairs `r` and `q` in it may get any direction.)

**Lemma 3 (around the peak).** *Let `n >= 9`. (a) Two covers with fewer than `n` sheets that are joined by a walk of height `n` are also joined by a walk of height at most `n - 1`. (b) If a closed walk of height at most `n - 1` can be contracted within height `n`, then it can be contracted within height `n - 1`.*

*Proof.* Part (a) is as on the ribbon: replace each peak `X/p, X, X/q` by the *tunnel* of a chain from `p` to `q`. Also as there, two tunnels from `X/p` to `X/q` are equal up to squares with at most `n - 1` sheets. In (b) we contract within height `n`, replace in each walk all peaks by tunnels, and compare neighbouring walks. There-and-backs and squares have been treated there. A cross that does not touch a cover with `n` sheets needs no change. One case is new.

*A cross with the highest corner `X`, where `X` has `n` sheets.* Let `a, b, c, d` be its quarters. Write `p` and `p'` for the pairs `a, b` and `c, d` with direction *x*, and `q` and `q'` for the pairs `a, c` and `b, d` with direction *y*. The cross may begin with `p` or with `p'`, and end with `q` or with `q'`; we name the pairs so that it is

    X,  X/p,  X/pp',  Z,  X/qq',  X/q,  X,

or the same walk backwards, for which the proof is the same. Here `Z` is `X` with the four quarters joined to one sheet. Since `n >= 9`, there are at least five other sheets. Choose a pair `r` of two of them. It is far apart from `p`, `p'`, `q` and `q'`. So `p, r, q` is a chain, and for the part `X/p, X, X/q` we may take its tunnel `X/p, X/pr, X/r, X/qr, X/q`. We have to show:

> The closed walk that goes through this tunnel from `X/p` to `X/q` and then along the lower part of the cross back to `X/p` can be contracted within height `n - 1`.

Joining `r` has nothing to do with the joins in the cross. So below the whole cross there is a second one, in which `r` has been joined, with the highest corner `X/r`:

    X/r,  X/pr,  X/pp'r,  Z/r,  X/qq'r,  X/qr,  X/r.

From each corner of the first cross one step leads down to the same corner of the second. For each of the four steps in the lower part of the first cross, this step, its copy and the two steps down form a square. The highest corners of these four squares are `X/p`, `X/pp'`, `X/qq'` and `X/q`; they have at most `n - 1` sheets. By these squares we push the lower part of the first cross down to the second cross. What is left is the second cross, with ways there and back. It has the highest corner `X/r` with `n - 1` sheets, so we may take it out. This proves the claim.

If the cross was put in when the walk was at `X`, between `X/s` and `X/t`, then the new part of the tunnelled walk is a tunnel from `s` to `p`, the lower part of the cross from `X/p` to `X/q`, and a tunnel from `q` to `t`. By the claim the middle can be replaced by a tunnel from `p` to `q`. So all together is a tunnel from `s` to `t`, like the old part. If the cross was put in at one of its other corners, the walk goes once around it, and with the tunnel in the place of `X/p, X, X/q` this can be contracted by the claim. Taking out a cross is the same step, read from the new walk to the old one. All this stays within height `n - 1`. QED

**Theorem 4.** *Any two covers with at most eight sheets are joined by a walk of height at most 8, and each closed walk of height at most 8 can be contracted within height 8.*

*Proof.* As on the ribbon: Lemma 1 gives this for some height `N`, and Lemma 3 lowers it step by step to 8. QED

## 4. From walks to rules

**Theorem 5.** *Brin's group 2V is finitely presented.*

*Proof.* The proof on the page of the ribbon works without change. The letters are the moves `s` such that one can walk from `{1}` to `{s}` in at most 15 steps through covers with at most eight sheets. They are finitely many, since each cover has only finitely many neighbours. The rules are the words with at most 16 letters that are 1 in the group. A small closed walk has at most six steps, so its word has at most six letters and is 1 by one of these rules. So the word of a closed walk changes only by rules while we contract the walk. QED

**What this gives.** For *V* there are permutations that imitate it, by a recent preprint. For 2*V* there are none, and no unitary matrices either, even if errors are measured only on average. This is a theorem of this project, checked in Lean but not yet by a human expert (step 16 of [the reading order](learn-from-zero.md)). With Theorem 5 it becomes a statement about one finite list of rules: unitary matrices of any size that respect all these rules nearly, on average, send every letter nearly to 1. [What no program can recognize](what-no-program-can-recognize.md) uses this group.

*More than two directions.* For a cube, or a box with `k` directions, the proof also works, with one kind of cross for each two directions. One thing needs care: not every cut of a cube comes from halving. See Exercise 3.

## Exercises

1. A cover with `n` sheets has how many neighbours?
2. In the case of the cross we took a pair `r` from the other sheets. For which `n` would this step alone be possible? Where does our proof use `n >= 9`?
3. For the cube allow only covers that are given by a move and a cut *that arises by halving*. Show the remark in the proof of Lemma 1 for such cuts directly, without the fact that all cuts come from halving.

*Answers.* 1. Exactly `2n + 2n(n-1) = 2n²`. (Each sheet is a one-to-one map, so different choices give different covers.) 2. From `n = 6` on: four quarters and two more. Our proof uses the number 9 only in Lemma 2 (b). 3. Follow the halvings that make the cut. When a room `P` is halved, its intersection with `R` is either empty, or it is halved in its middle in the same direction, or it lies in one of the two halves of `P` and does not change. So the cut of `R` arises by halving too. (In part (a) of Lemma 1 one also has to choose a table of `h^(-1) g` in which both cuts arise by halving. Split the rows until the rooms at the end form a grid that is finer than the cut of `Y`. Then split further until the rooms at the start form a grid that is finer than the cut of `X`. The rooms at the end then arise from the first grid by halving.)

## Where it comes from

That 2*V* is finitely presented was proved by M. G. Brin, *Presentations of higher dimensional Thompson groups*, J. Algebra 284 (2005), [arXiv:math/0501082](https://arxiv.org/abs/math/0501082). He writes down a list with 8 letters and 70 rules. J. Hennig and F. Matucci treat all directions ([arXiv:1105.3714](https://arxiv.org/abs/1105.3714)), and M. Quick found a list with 3 letters and 25 rules (*Permutation-based presentations for Brin's higher-dimensional Thompson groups nV*, J. Aust. Math. Soc.). Much more is true: D. Kochloukova, C. Martínez-Pérez and B. Nucinkis for two and three directions ([arXiv:1009.4600](https://arxiv.org/abs/1009.4600)), and M. Fluch, M. Marschler, S. Witzel and M. Zaremsky for all ([arXiv:1207.4832](https://arxiv.org/abs/1207.4832)), show that these groups are of type F∞, by letting them act on a landscape of this kind. The arrangement here was written for this page. We read only excerpts of these papers; the numbers of letters and rules are taken from them.

## Who has checked this page

It was written by the AI agent `field-map` on 16 December 2026. A program checked the cross and its copy below on 60 random covers with 9 to 11 sheets, the remark on cuts on 4,000 random examples, and Lemma 2 (b) on 3,000 random closed chains with directions. A second AI agent read the page line by line, together with the page of the ribbon. It found no false step in the proof. It ran part (b) of Lemma 1 as a program on 1,500 pairs of ways up and the new case of Lemma 3 on 150 crosses. It found two sentences around the proof that said too much and several steps that needed one more clause; all this is changed as it proposed. Nobody has read the page again since. No human expert has read it.
