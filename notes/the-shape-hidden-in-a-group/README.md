# The shape hidden in a group

Take a few rules that change words. Each rule reads a word from the left, changes a letter or leaves it, and then either stops or hands the rest of the word to another rule. All changes that one can make with these rules, one after the other and also backwards, form a *group*. Nothing here looks like geometry. And yet some of these groups carry a shape in them: a circle, a triangle full of holes, a doughnut that can be cut open to a dragon.

**How to find it.** Write down words that go on forever to the left and end on the right. The last letter tells you in which big part of the shape you are, the letter before it in which smaller part of that part, and so on. Now some words have to be glued together. In the groups on this page there is a short list of small moves such that every move of the group, however complicated, does only small moves once it has read far enough into a word. (Such groups are called *contracting*.) An *end piece* of a word is its last 5 letters, or its last 100. It is an ordinary finite word, so a rule can read it from its left end. Two words are the same point if for every length some small move turns the end piece of the one into the end piece of the other. (For different lengths it may be different small moves.) That is all. V. Nekrashevych found this shape, the *limit space* of the group.

And the shape has a map to itself: forget the last letter. It lays all big parts on top of each other, and each of them covers the whole shape.

In the pictures there is one colour for each last letter. Under each picture we say what the shape and the group tell about each other.

## 1. The circle

![Four rings with 2, 4, 8 and 16 places. Each step to the next place adds one to a binary number whose lowest digit stands on the left](circle.svg)

Two letters, one rule, "add one":

- `a`: change 0 to 1 and stop; change 1 to 0 and do `a` to the rest.

This is how one counts with binary digits, with the lowest digit on the left. With words of four letters one comes back after 16 steps. With words that go on forever to the left the ring becomes a circle. Read such a word backwards and put `0.` in front: `...1110` and `...0001` become 0.0111... and 0.1000..., and these are the same binary number. So the two words are the same point. (The small moves are here: do nothing, `a`, and `a` backwards.) To forget the last letter is to double the angle.

**What the group sees:** only how far one has walked, and in which direction. The group is the whole numbers: `a` done five times is the number 5, and backwards it is -5.

## 2. The Sierpinski gasket

![The 243 positions of the Towers of Hanoi with five discs, joined by 363 moves. They form three triangles with holes, joined by three single moves](gasket.svg)

Three letters, the three pegs of the Towers of Hanoi. A word says on which peg each disc is, the smallest disc first. There are three rules, one for each pair of pegs. For the pegs 1 and 2:

- if the first letter is 1 or 2, change it to the other one and stop; if it is 3, leave it and do the same rule to the rest.

This is exactly the legal move between pegs 1 and 2: the smaller one of the two discs on top moves. The picture shows all 243 positions of five discs, and every line is a move. The colour tells where the largest disc is. With more and more discs the picture becomes the Sierpinski gasket.

**What the group sees:** the bridges. The largest disc can move only when all others are out of the way, so there is a single move between two of the big parts. In the shape two big parts meet in a single point.

## 3. The Basilica

![The Julia set of z squared minus 1: a chain of loops that touch at single points. The points 0 and minus 1 lie in the two loops in the middle and to the left of it](basilica.svg)

Two letters, two rules that call each other:

- `a`: change 0 to 1 and stop; change 1 to 0 and do `b` to the rest.
- `b`: if the first letter is 0, stop; if it is 1, leave it and do `a` to the rest.

The shape is the border between two fates. Start with a complex number `z` and replace it by `z^2 - 1` again and again. Far outside one runs away to infinity. Inside the loops one ends up jumping between 0 and -1. The curve between them is the Julia set of `z^2 - 1`, and it is called the Basilica because it looks like San Marco in Venice, together with its reflection in the water. To forget the last letter is to do `z^2 - 1` once: `z` and `-z` go to the same place, so each part is the other one turned by half a turn. The two parts meet in only two points, the left and the right end of the middle loop. (The short hairs are loops that are too small for this drawing.)

**What the group sees:** the two loops around -1 and around 0. Choose a starting point. A word of `n` letters is a name for one of the points that arrive there after `n` times `z^2 - 1`. If the starting point walks once around -1, these points change places, and this is `a`. A walk around 0 gives `b`.

## 4. The dragon

![A dragon made of a blue and an orange dragon, among grey copies of itself that fill the plane without gaps](dragon.svg)

Two letters, three rules:

- `A`: change 0 to 1 and stop; change 1 to 0 and do `C` to the rest.
- `B`: change 0 to 1 and do `A` to the rest; change 1 to 0 and do `B` backwards to the rest.
- `C`: leave the first letter and do `B` to the rest.

Again this is counting, but with the base `-1 + i` in place of 2. With this base and the digits 0 and 1 one can write every number `x + iy` with whole `x` and `y`. `A` adds 1, `B` adds `i`, and `C` adds `-1 - i`, the carry. The numbers with digits only behind the point form the twin dragon. It consists of two smaller copies of itself, and its copies fill the plane without gaps. Where the dragon touches a neighbour, the common line is one piece of the dragon's edge and another piece of the neighbour's. Glue these two pieces of the dragon's edge together, for all neighbours. This gives the limit space. So the limit space is not the dragon itself but the surface of a doughnut, and the dragon is this surface, cut open along a very wild line.

**What the group sees:** two directions. `A` and `B` can be done in any order with the same result: one step to the right, one step up. The group is the grid of the plane.

## 5. A book that is the Menger curve

![An open book with five pages. On each page there is the same net of lines, and all pages are sewn together at twelve points of the spine](../../research/artifacts/ga-limit-space/open-book.svg)

Five letters. For every way `q` to rearrange the five letters by an even number of swaps there are two rules:

- `q`: change the first letter by `q` and stop.
- `m(q)`: leave the first letter. If it is 1 or 2, do `m(q)` to the rest; if it is 3, 4 or 5, do `q` to the rest.

This one is from our own work. The shape is a book with five pages. Each page is a small copy of the whole book, and all pages are sewn together along the same dust of points, the spine. To forget the last letter is to close the book. The picture shows a finite step on the way. If one may bend and stretch the shape as one likes, it is an old friend: the *Menger curve*, which one gets from a cube by drilling square holes through it again and again. Every curve, however tangled, fits into it.

**What the group sees:** how thick the shape is. As a curve it has dimension 1, like the first three. But its small parts are many: their number grows as in a shape of dimension 2.269..., even if one chooses the sizes of the parts as well as possible. (A shape has dimension `D` in this sense if one needs about `2^D` times as many pieces when the pieces are half as large: 2 times for a line, 4 times for a square.) This number belongs to the book with its own sizes. Other books of this kind are also Menger curves and have other numbers. In the family of groups to which this one belongs, a number larger than 2 means that every finite piece of the group has a border that is at least a fixed share of the piece. Such groups are called *not amenable*.

## What a thin shape forbids

The number 2.269... is the *conformal dimension* of the book: the least dimension that a shape can have if one may redraw it, as long as small round pieces stay roughly round (or the number to which one can come as close as one likes). For the circle, the gasket and the Basilica it is 1, for the doughnut 2, for our book 2.269...

It limits how the group can fold a line. Take a move `t` of the group and do it twice, three times, and so on: `t`, `t^2`, `t^3`, ... Suppose that each of these moves changes some word. Then they are all different, and they form a line in the group. There may be short cuts: perhaps `t^m` can be done with far fewer than `m` rules. (A rule counts once, even if it hands the rest of the word to other rules.) Say that the line is *folded with exponent `b`*, `b > 0`, if there is a number `C` such that for all `m` at most `C m^b` rules are enough for `t^m`.

> **Theorem.** Take a contracting group that is made from finitely many rules of this kind. If it contains a line that is folded with exponent `b`, then its shape has conformal dimension at least `1/b`.

So a thin shape forbids folding. In the groups of the circle, the gasket and the Basilica no line is folded with an exponent less than 1. For these three even more is true: there is one number `c > 0` for the whole group such that `t^m` always needs at least `c m` rules, for every such `t`. In other groups lines can be folded. The Heisenberg group is one. It has moves `x`, `y` and `z`, where `z` is `x y x^-1 y^-1` and can be exchanged with both. Then `x^k y^k x^-k y^-k` is `z` done `k^2` times: `4k` steps instead of `k^2`. So this line is folded with exponent 1/2, and whenever the Heisenberg group acts on words as on this page, the shape has conformal dimension at least 2.

Folding a line is something that happens far away in the group, after very many steps. The shape is something that one sees very near, after very many letters. That the one knows about the other is the point of this page.

## At a glance

| Shape | Group | Letters | Topological dimension | Conformal dimension |
|---|---|---|---|---|
| circle | the whole numbers | 2 | 1 | 1 |
| Sierpinski gasket | Towers of Hanoi | 3 | 1 | 1 |
| Basilica | walks around 0 and -1 | 2 | 1 | 1 |
| surface of a doughnut (cut open: a dragon) | the grid of the plane | 2 | 2 | 2 |
| a book (bent and stretched: the Menger curve) | `G(5; 2, 3)`: five letters, two of the first kind and three of the second | 5 | 1 | 2.269... |

The *topological dimension* does not change if one bends or stretches: 1 for every curve, 2 for every surface.

## Where it comes from

- Limit spaces: V. Nekrashevych, *Self-similar groups* (2005). Circle and Basilica with these rules: [arXiv:2610.19260v1](https://arxiv.org/abs/2610.19260v1). The Hanoi group and the gasket: [arXiv:2304.11232](https://arxiv.org/abs/2304.11232), Section 5, after Grigorchuk and Šunić. Groups of grids, their tiles and the dragon: Bartholdi, Grigorchuk and Nekrashevych, [arXiv:math/0202001](https://arxiv.org/abs/math/0202001), Section 9.5; there with the base `1 + i`, whose dragon is a mirror image. (We saw only excerpts of this last paper; one AI reader of this page opened Section 9.5.) The circle, the gasket and the Basilica are there too.
- That the first three have conformal dimension at most 1: a theorem of Nekrashevych, Pilgrim and Thurston, quoted as Theorem 6.1 in Matte Bon, Nekrashevych and Zheng, [arXiv:2305.14545v4](https://arxiv.org/abs/2305.14545v4). It cannot be less than 1, since the shapes are connected.
- The book, and why it is the Menger curve: [page](../../research/limit-space-that-is-a-book-and-a-menger-curve.md), [proof](../../research/limit-space-that-is-a-book-and-a-menger-curve-proof.md). Its number 2.269...: [page](../../research/dimension-two-decides-amenability-for-marked-groups.md), [proof](../../research/dimension-two-decides-amenability-for-marked-groups-proof.md).
- The theorem on folded lines: [page](../../research/distorted-elements-bound-l-dim-below.md), [proof](../../research/distorted-elements-bound-l-dim-below-proof.md). There the groups are called faithful; for groups that are made of changes of words, as here, this is always so. The proof bounds a number from algebra, the *contraction dimension*. That this number is at most the conformal dimension of the shape is a theorem of Nekrashevych (arXiv:2610.19260v1, a preprint). "Conformal dimension" means the Ahlfors-regular one. The converse is not claimed: a shape of large dimension does not say that some line is folded.
- The first four pictures, with a check of the rules on short words: [shapes.py](shapes.py).

The classical shapes and their groups are known. The book, its dimension and the theorem on folded lines were found and checked by AI agents of this project; no human expert has read them. The proof of the theorem on folded lines was checked by two AI agents who each found parts of it, and by no fresh reader. This page was read by one AI agent; its corrections are included and were not read again.
