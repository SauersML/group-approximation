# Ribbon and square: the groups V and 2V

Cut a ribbon into pieces, stretch or shrink the pieces, and glue them together in another order. All ways to do this form a group, Thompson's group *V*. Do the same with a square and you get Brin's group 2*V*. The two groups look like brothers. Both are infinite and simple, and a finite list of moves generates each of them: this page proves it. But a square has a second direction, and that changes everything. Permutations of finite sets can imitate *V*, by a recent preprint. They cannot imitate 2*V*, and neither can matrices that keep lengths. This last statement is a theorem of this project. It is checked in the proof checker Lean, but not yet by a human expert.

You need to know what a group, a normal subgroup, a quotient group and a homomorphism are. A *conjugate* of `h` is an element `g h g^(-1)`. Nothing on this page is claimed to be new, except the theorem about 2*V* that is quoted near the end.

## The ribbon

A *point* of the ribbon is an endless string of the digits 0 and 1. The first digit says whether the point lies in the left or in the right half, the second digit whether it lies in the left or right half of this half, and so on. (So 0111... and 1000... are two different points, one on each side of the middle.) A *word* is a finite string of digits. For a word `u` let the *room* `[u]` be the set of all points that begin with `u`. The room of the empty word is the whole ribbon. Two rooms are either disjoint, or one contains the other: `[u]` contains `[v]` exactly if `v` begins with `u`.

A *cut* is a list of finitely many disjoint rooms that together are the whole ribbon. A **move** is given by two cuts with the same number of rooms, `[u_1], ..., [u_n]` and `[v_1], ..., [v_n]`:

    u_i z  goes to  v_i z      for each i and each endless string z.

So the beginning is replaced and the rest stays as it is. The list of the pairs `u_i -> v_i` is a *table* of the move, and each pair is a *row*.

![Left: a ribbon is cut into the rooms 0, 10 and 11, and the three pieces are stretched or shrunk and glued together in another order. Right: another move, repeated three times; it shrinks the left half into itself again and again, towards the point 000...](ribbon.svg)

**The moves form a group,** *V*. One may split a row `u -> v` into the two rows `u0 -> v0` and `u1 -> v1` without changing the move. Let two moves be given. Split rows until the rooms at which the first one ends are the rooms at which the second one starts. This is possible: one can split until all these words have the same length. Then the two tables can be put together, and this is a table of the product. We write `g h` for "first `h`, then `g`". The inverse has the table with all arrows turned round.

**Cuts come from halving.** *Each cut arises from the whole ribbon if one halves one room after the other.* If the cut has more than one room, no room of it crosses the middle, so the left half and the right half are cut separately, each into fewer rooms. Continue there.

So a cut into `n` rooms is made by `n - 1` halvings.

## The square

A point of the square is a pair `(x, y)` of two endless strings of digits. A *room* `[p, q]` consists of all points `(x, y)` such that `x` begins with `p` and `y` begins with `q`; it is a rectangle. Cuts, moves and tables are as before, with rows

    (p u, q v)  goes to  (p' u, q' v).

Now a row can be split in two ways, by the next digit of `x` or by the next digit of `y`. Again one can split until all words for `x` have one length and all words for `y` have one length. So the moves form a group. This is 2*V*.

![Left: the baker's move F. The left half of the square becomes the lower half, the right half becomes the upper half. After two steps the two colours lie in four layers. Right: a move with three rooms](square.svg)

**The baker's move** `F` takes the first digit of `x` and puts it in front of `y`:

    F(i x, y) = (x, i y)      for i = 0, 1.

It cuts the square into a left and a right half, stretches both to full width, and lays the right one on the left one. We shall use it again and again.

**Cuts come from halving, here too.** *Proof.* Let a cut have more than one room. A room that crosses the vertical middle line has the full width: it is `[empty, q]`. A room that crosses the horizontal middle line has the full height: it is `[p, empty]`. These two would meet in `[p, q]`, so they would be the same room, and this room would be the whole square. So one of the two middle lines is crossed by no room. Halve the square along this line and continue in both halves. QED (With three directions this is false. One can cut a cube into boxes such that every middle plane is crossed.)

From now on "the group" is *V* or 2*V*, and we prove things for both at once.

## Swaps generate everything

Let `A` and `B` be two disjoint rooms. The *swap* of `A` and `B` exchanges them, each point keeping its rest, and leaves all other points where they are. If one halves `A` and `B` in the same way, into `A_0`, `A_1` and `B_0`, `B_1`, then the swap of `A` and `B` is the product of the swaps of `A_0, B_0` and of `A_1, B_1`. We call this *splitting a swap*.

**Theorem 1.** *Each move is a product of swaps.*

*Proof.* Let `W` be the subgroup that the swaps generate. Three remarks.

(a) *`W` is a normal subgroup.* Let `g` be a move. Split the swap of `A` and `B` into swaps of rooms `A_j` and `B_j` so small that each of them lies in one row of a table of `g`. Then `g` times this swap times `g^(-1)` is the product of the swaps of `g(A_j)` and `g(B_j)`.

(b) *Let `T` and `T'` be two cuts into `n` rooms.* Take a move that carries the rooms of `T` to the rooms of `T'`, each in one row. Any other such move is this one, followed by a permutation of the rooms of `T'`. A permutation is a product of exchanges of two things, so here it is a product of swaps, an element of `W`. So all these moves become one single element of the quotient group (all moves)`/W`. We call it `T -> T'`. For three cuts, `T -> T'` followed by `T' -> T''` is `T -> T''`. We have to show that `T -> T'` is always 1.

(c) *Halve one room of `T` and one room of `T'`, in the same direction.* By (b) we may choose the move such that it carries the one room to the other. So the same move serves for the new cuts, and `T -> T'` has not changed.

*The ribbon.* Both `T` and `T'` arise from the whole ribbon by `n - 1` halvings. By (c), used `n - 1` times, `T -> T'` is the same as (whole ribbon) `->` (whole ribbon), and this is 1.

*The square.* Now halvings have directions. Write down the list of directions in which `T` was made, for example `x y y x`. If `T` and `T'` have the same list, the argument for the ribbon works. So the element `T -> T'` depends only on the two lists. We say that two lists of the same length are *equal in effect* if this element is 1. This is so if some cut can be made in both ways.

- *After the first place the order does not matter.* If there are at least two rooms, one can halve one of them by `x` and another one by `y`, in either order, with the same result.
- *`x y y` can be replaced by `y x x`, and the other way round.* For a room can be cut into four quarters in these two ways. This holds at the beginning of the list, for the whole square, and also later, for a single room.
- *We may add the same directions at the end of both lists,* by (c).

Let two lists of the same length be given; if the length is 0 there is nothing to show. Add `x y y y` to both. Consider one of the new lists. If it begins with `x`, put two of the later `y` behind it and replace `x y y` by `y x x`. Now the list begins with `y`, and later in it there are at least one `y` and at least one `x`. As long as there are two or more later `y`, replace a later `x y y` by `y x x`. This removes one `y` each time. In the end there is `y` at the beginning, one later `y`, and the rest is `x`. Both lists end in this form, and they have the same length. So they are equal in effect. QED

For example, the baker's move is a product of swaps. This is not obvious (Exercise 5).

## A finite list is enough

**Theorem 2.** *The swaps of rooms whose words have at most three digits generate the group.* These are finitely many.

*Proof for the ribbon.* Call these swaps *short*. Take the swap of `[u]` and `[v]`, and let `u` have at least four digits. Let `a` be the word of the first three digits of `u`. Then `[v]` either lies in `[a]` or is disjoint from it, since `v` is not a beginning of `u`. We look for a word `b` with two digits such that `[b]` is disjoint from `[a]` and, if `[v]` does not lie in `[a]`, also from `[v]`. There are four words with two digits, and one of them is a beginning of `a`. If `v` has two or more digits, it forbids at most one more. If `v` has only one digit, then `u` begins with the other digit, and there is a second room with two digits in this half. So `b` exists. Let `s` be the short swap of `[a]` and `[b]`. Then `s` times our swap times `s` is a swap in which `u` has become shorter, and `v` has become shorter too or has not changed. Repeat until both words have at most three digits.

*Proof for the square.* We may split our swap until all four words of its two rooms are not empty. Let the rooms be `[p, q]` and `[p', q']`. They are disjoint, so `p` and `p'` are different beginnings of which none begins with the other, or this holds for `q` and `q'`. Say it holds for `p` and `p'`; the other case is the same with `x` and `y` exchanged. We use this: if a room `C` is disjoint from `A` and `B`, then

    swap(A, B) = swap(A, C) swap(C, B) swap(A, C).                (1)

*If `[q]` and `[q']` are disjoint too,* take `C = [p, q']`. Then (1) contains one swap in which only the words for `y` differ, and one in which only the words for `x` differ. *If they are not disjoint,* `q` and `q'` begin with the same digit. Let `e` be the other digit and `C = [p, e]`. In (1) the first swap changes only `y`, and for the second one we are in the case before.

So it is enough to make swaps of rooms `[p, q]` and `[p', q]` with the same `q`, and the same with `x` and `y` exchanged. Shorten `p` and `p'` as on the ribbon, with swaps of full strips `[a, empty]` and `[b, empty]`. These do not touch `q`. Shorten `q` in the same way with strips `[empty, a]` and `[empty, b]`. QED

## No normal subgroups

**Theorem 3.** *The group is simple: its only normal subgroups are 1 and the whole group.* It is also infinite, since there are infinitely many swaps.

*Proof.* Let `N` be a normal subgroup and `f` in `N` with `f` not 1. Then `f` moves some point. Around this point take a room `R` so small that it lies in one row of `f` and that the room `f(R)` is disjoint from it.

*Step 1. If `g` and `h` do nothing outside `R`, then `g h g^(-1) h^(-1)` lies in `N`.* The element `n = g f g^(-1) f^(-1)` is a product of two elements of `N`. It is also `g k` with `k = f g^(-1) f^(-1)`, and `k` does nothing outside `f(R)`. So `k` commutes with `g` and with `h`. Hence `n h n^(-1) h^(-1) = g h g^(-1) h^(-1)`, and the left side lies in `N`.

*Step 2. `N` contains a swap.* Take two disjoint rooms `A` and `B` in `R` and halve both in the same way. Let `g` be the swap of `A_0` and `B_0`. Let `h` exchange `A_0` with `A_1` and `B_0` with `B_1`. Then `h g^(-1) h^(-1)` is the swap of `A_1` and `B_1`. So `g h g^(-1) h^(-1)` is the swap of `A` and `B`, by splitting.

*Step 3. `N` contains all swaps.* Let `C` and `D` be disjoint rooms that do not fill the whole space. Some move carries `A` to `C` and `B` to `D`, each in one row: cut what is left outside `A` and `B` into rooms (on the square with a fine grid), and also what is left outside `C` and `D`, and halve these rooms until the two numbers agree. (Something is left outside `A` and `B`, since `f(R)` is disjoint from `R`.) This move conjugates the swap of `A` and `B` to that of `C` and `D`. If `C` and `D` fill the whole space, split their swap; the two parts are of the kind just treated.

By Theorem 1 `N` is everything. QED

**What follows at once.** By [Malcev's theorem](shadow-mod-p.md) an infinite simple group with finitely many generators has only the trivial homomorphism to matrices of finite size over a field, and so also to finite groups. So neither *V* nor 2*V* has any exact finite picture, except the one in which every move does nothing. Up to here the brothers do not differ. The difference appears when one allows small errors.

## Two workers in one room

In 2*V* some moves change only `x`, by a move of *V*, and some change only `y`. They form two copies of *V*, call them `V_x` and `V_y`. **Each element of `V_x` commutes with each element of `V_y`.** Whether one first changes `x` and then `y` or the other way round, the result is the same. Still both are at work everywhere: in every room of the square, however small, there are points that `V_x` moves and points that `V_y` moves.

Can two copies of *V* do this on a ribbon? They can commute if one of them works in the left half and the other one in the right half. But where a move of one copy squeezes a room, the other copy can do nothing at all.

Let us say that a move `a` of the ribbon *shrinks* the room `[u]` if `a(u z) = u v z` for all `z`, with a fixed word `v` that is not empty. So `[u]` is carried into itself, and if one repeats `a`, the room shrinks to the point `u v v v ...`

**Theorem 4 (no room for two).** *Let a move `a` of the ribbon shrink the room `[u]`. Let `B` be an infinite simple subgroup of V, for example a copy of V, such that each element of `B` commutes with `a`. Then no element of `B` moves any point of `[u]`.*

![Left: on the square a worker A squeezes a strip from right to left, again and again, and a worker B moves things up and down in the same strip; the order does not matter. Right: on the ribbon A squeezes a room towards the point p; if B, a whole copy of V, commutes with A, then B must leave p where it is, must do nothing close to p, and so must do nothing in the whole room](two-directions.svg)

*Proof.* Let `P` be the set of all points `u v v v ...` for all rooms `[u]` that `a` shrinks, each with its word `v`.

*`P` is finite.* Let `p = u v v v ...` be such a point. It lies in one row `c -> d` of a table of `a`. Close to `p` the move `a` puts in as many digits as `v` has. So `d` is longer than `c`. As `a` leaves `p` where it is, `p` begins with `c` and with `d`. So `d = c w` with a word `w` that is not empty, and `p = c w w w ...` is determined by the row. So there are at most as many points in `P` as there are rows.

*`B` permutes `P`.* Let `b` be in `B`. If `k` is large, `[u v^k]` lies in one row of `b`, so `b(u v^k z) = e z` for some word `e`. Then

    a(e z) = a b(u v^k z) = b a(u v^k z) = b(u v^k v z) = e v z.

So `a` shrinks the room `[e]`, and `b(p) = e v v v ...` is in `P`.

*`B` leaves each point of `P` where it is.* `B` acts on the finite set `P`. The elements that act trivially form a normal subgroup `K` of `B`, and the quotient `B/K` is finite. As `B` is infinite, `K` is not 1. As `B` is simple, `K = B`.

*`B` does nothing close to `p`.* Now `b(p) = p` for all `b`. Take `k` and `e` as above. The number (length of `e`) - (length of `u v^k`) says how many digits `b` puts in close to `p`. It does not depend on `k`: one more `v` makes both words longer by the same amount. So all beginnings of `p` that are long enough give the same number. Hence for a product of two elements of `B` the numbers add up, and we have a homomorphism from `B` to the integers with addition. Its kernel is a normal subgroup. If the kernel were 1, `B` would be commutative, and an infinite simple group is not. So the kernel is `B`: the number is always 0. Then `e` and `u v^k` are beginnings of the same point `p` and have the same length. So they are equal, and `b` does nothing in the room `[u v^k]`.

*`B` does nothing in `[u]`.* The move `a^k` carries `u z` to `u v^k z`, where `b` does nothing. So `b(u z) = a^(-k) b a^k (u z) = a^(-k)(u v^k z) = u z`. QED

It is important that `B` is a large group. One single move that commutes with `a` can do more: `a` itself is an example.

On the square the same proof breaks at its first step. An element of `V_x` that shrinks a strip `[u, empty]` shrinks it to a line and not to a point, and on this line the elements of `V_y` can do what they like.

## One move for a million copies

The second direction is good for something: it can store addresses. Let `s` be a move that changes only `x`. We want to do `s` in many strips at once, that is, `(w x, y) -> (w s(x), y)` for all words `w` of `k` digits. These are `2^k` strips.

Fix a finite list of moves that generates the group. These moves and their inverses are the *letters*. How many letters does one need?

**Theorem 5.** *(The square.) `F^(-k) s F^k` does `s` in each of the `2^k` strips. So this costs only `2k` letters more than `s`, if `F` is one of the letters.*

*(The ribbon.) Let each letter have a table of at most `R` rows, and let `s` be a move that is not 1. If a move does `s` in `N` disjoint rooms, that is, `w_i z -> w_i s(z)` for `i = 1, ..., N`, and anything elsewhere, then it is not a product of fewer than `(2N - 1)/(R - 1)` letters.*

![Four strips of the square are lined up by the baker's move, one single move serves them all, and the strips go back](book/pictures/baker.svg)

*Proof for the square.* `F^k` takes the `k` digits of `w` away from `x` and puts them in front of `y`, in reversed order. Then `s` works on what is left of `x`. Then `F^(-k)` brings the digits back. QED

*Proof for the ribbon.* *Few letters, few rows.* If two moves have tables with `m` and `n` rows, their product has one with at most `m + n - 1` rows. For the product one needs a common refinement of a cut with `m` rooms and a cut with `n` rooms. Do the `m - 1` halvings for the first one, and then those of the `n - 1` halvings for the second one that are still needed. This makes at most `1 + (m - 1) + (n - 1)` rooms. So a product of `L` letters has a table with at most `1 + L(R - 1)` rows.

*Many copies, many rows.* Take a table of our move. Suppose that the room `[c]` of a row `c -> d` contains one of the rooms `[w_i]`, so `w_i = c t`. Then the move carries `[w_i] = [c t]` to `[d t]`. But it carries `[w_i]` to itself, since it does `s` there. So `d = c`, and `s` would be 1. So each `[w_i]` is cut into at least two rooms of the table, and `2N <= 1 + L(R - 1)`. QED

A million copies cost 40 extra letters on the square, since `2^20` is more than a million. On the ribbon they cost at least two million letters divided by `R`, more or less.

Where does the proof for the ribbon break on the square? If one lays a cut with `m` rooms over a cut with `n` rooms, there can be `m n` rooms. So the number of rows can double with each letter, and it does for the powers of `F`.

(If `s` changes `y` too, one needs a few more moves of the kind of `F`, and the cost is still at most a constant times `k`. This is Lemma 3 of the [text on 2*V*](../research/artifacts/two-tapes-illustrated/ideal.pdf).)

## What follows

To *imitate* a group means to choose for each move a permutation of a finite set, or a matrix that keeps lengths, such that products go to products up to small errors, and different moves stay clearly different. The [book](book/01-what-imitation-means.md) has the exact definitions.

**Theorem (proposed proof of this project).** *Neither permutations of finite sets nor matrices that keep lengths can imitate 2V. In every attempt all moves come close to doing nothing, as the errors become small, whether one measures errors in the worst direction or on average. So 2V is not sofic, not hyperlinear and not MF.*

We do not prove it here, but here is the reason in short.

1. *Doing something in `N` rooms at once has one price, and the rooms share it.* In a finite imitation a move that costs `c` letters disturbs a thing that hardly feels the single letters at most `c` times as much. If this move does the same in `N` rooms, the average room gets at most about `c` divided by the square root of `N` times as much, by Pythagoras. On the square `c` is about `log N`. So the average room feels almost nothing. On the ribbon `c` is at least a constant times `N`, and this argument gives nothing.
2. *A room can play the part of a half.* In both groups any room, except the whole world, can be stretched to a half of the world, and at the same time all the rest is squeezed into the other half. In a finite system a part is smaller than the whole, and it cannot play this game for ever.

Alone, neither of the two prevents imitation. *V* has the second one, and by a recent preprint permutations imitate *V* as well as one likes (Chaudkhari, Juschenko and Muliarchyk, [arXiv:2610.25415](https://arxiv.org/abs/2610.25415)). [Chapter 3](book/03-paradox-and-cheap-copying.md) of the book tells how both together lead to a contradiction, and gives an example of a group that copies cheaply and can be imitated.

| | *V*, the ribbon | 2*V*, the square |
|---|---|---|
| infinite, simple, finitely many generators | yes (Theorems 2 and 3) | yes (Theorems 2 and 3) |
| exact finite pictures | none | none |
| two commuting copies of *V* at work in the same rooms | not in a room that a move of one copy shrinks (Theorem 4) | yes, everywhere |
| letters for `N` copies | at least a constant times `N` (Theorem 5) | at most about 2 log₂ `N` more than for one copy, if the move changes only `x` (Theorem 5) |
| can be imitated by permutations | yes, by a preprint of 2026 | no, by the theorem above |

**How far one can trust the theorem about 2*V*.**

- The proof was found and written by AI agents. Three other AI agents of the same project have read [the text](../research/artifacts/two-tapes-illustrated/ideal.pdf), separately, and found no gap. No human expert has checked it.
- There is a complete proof in the proof checker Lean, without any assumption that stands for a quoted fact ([page with the links](../research/brin-2v-trivial-maps-to-matrix-ideal-quotients.md)). A computer has checked each step of it. It follows the text, but the text itself is not what the computer has read. And that the definitions in the Lean files say what they should say has been read by AI agents only.
- It speaks only of matrices that keep lengths (unitary matrices) and of permutations. We do not know whether 2*V* can be imitated in weaker senses, for example by other finite groups with a distance (*weakly sofic*).
- 2*V* was not the first group of this kind. That some group cannot be imitated by permutations was first shown by OpenAI, and for matrices with averaged errors by Liu, and by Alekseev, Liu and Thom, all in 2026. For cubes with many directions in place of the square Sauer and Schesler, with an appendix by Fournier-Facio, proved the same ([arXiv:2610.09524](https://arxiv.org/abs/2610.09524)). The [overview](ga-overview.md) tells who found what.

## Where this comes from, and what is only quoted

*V* was found by Richard Thompson in 1965; 2*V* is due to Matthew Brin ([arXiv:math/0406046](https://arxiv.org/abs/math/0406046)). Brin proved there that it is simple, and later that swaps generate it ([arXiv:0904.2624](https://arxiv.org/abs/0904.2624)). The proofs of Theorems 1 to 3 above are written for this page. Theorems 1 and 2 for the square are also proved in Lean, by another road ([page](../research/brin-2v-generated-by-short-swaps.md)). Theorem 4 is a small case of what is known about elements of *V* that commute (Bleak and others, [arXiv:1107.0672](https://arxiv.org/abs/1107.0672)); there are much stronger results of this kind, for example that *V* does not contain the free product of **Z**² and **Z** (Bleak and Salazar-Díaz, [arXiv:0911.0979](https://arxiv.org/abs/0911.0979)), while 2*V* does (Salo, [arXiv:2103.06663](https://arxiv.org/abs/2103.06663)). We have seen only excerpts of these papers.

That *V* is finitely presented, that is, that finitely many rules are enough, is proved on the next page, [The rules of the ribbon](rules-of-the-ribbon.md). The same for 2*V* is proved in [The rules of the square](rules-of-the-square.md) (this is due to Brin, for more directions see Hennig and Matucci, [arXiv:1105.3714](https://arxiv.org/abs/1105.3714)). Not proved on any of these pages: the two theorems on imitation; and that all moves, also those that change `y`, have cheap copies in 2*V*.

## Exercises

1. Write the swap of `[0]` and `[1]` on the ribbon as a product of two swaps of smaller rooms.
2. The first picture shows a move that shrinks `[0]`. Is there one that shrinks both `[0]` and `[1]`?
3. Find two different moves of the ribbon that commute and both move every point, such that each of them, done twice, is 1. Why does this not contradict Theorem 4?
4. Show that `F^k` has no table with fewer than `2^k` rows. *Hint:* what does it put in front of `y`?
5. (Longer.) Write the baker's move as a product of swaps. *Hint:* follow the proof of Theorem 1; cuts with six rooms are enough. Eleven swaps can do it. We do not know the smallest number.

## Who has checked this page

It was written by the AI agent `field-map` on 16 December 2026. One other AI agent read it once, as a student and as a referee, tested parts of it with small programs, and found the five theorems and their proofs correct. It asked for repairs in the wording, the credits and one caption, and it proposed the present proof of the second half of Theorem 5, which is simpler than the first one and needs less. All this is done; nobody has read the page again since. No human expert has read it.
