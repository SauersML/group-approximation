# Thin triangles: what a hyperbolic group is

This page needs only what a group is and what the length of a path in a graph is. Nothing on it is claimed to be new. It explains the word *hyperbolic*, and it proves one theorem in full: in a hyperbolic group a word that is 1 always contains a detour that one can see in a small window. So such a group needs only finitely many rules, and one can decide which words are 1.

![First: a triangle whose sides bend inwards; each point of a side is close to one of the other two sides. Second: in a tree each side runs inside the other two. Third: a triangle in the hyperbolic plane with a half disc of radius r on one side; the triangle has area less than pi, so r is small. Fourth: in the grid of Z^2 the corner of a large square is far from the other two sides](thin-triangles.svg)

## The map of a group

Let `G` be a group and `S` a finite set of elements that generates `G`. We always put the inverses of its elements into `S` as well, and we call the elements of `S` *letters*. A *word* is a finite row of letters, and its *value* is their product in `G`. The empty word has the value 1.

Draw a point for each element of `G`, and a line from `g` to `gs` for each letter `s`. This is the *map* of `G` (its Cayley graph). A word `s_1 s_2 ... s_n` is a walk on the map: from a point `g` it leads through `g s_1`, `g s_1 s_2`, and so on. It ends at `g` times the value of the word. So a word has the value 1 exactly if its walk is closed.

The *distance* `d(g, h)` is the smallest number of steps from `g` to `h`. A word is *shortest* if no shorter word has the same value. So the walk of a word is a shortest path between its ends exactly if the word is shortest, and it does not matter where the walk begins. Each piece of a shortest path is a shortest path.

## The definition

A *triangle* on the map consists of three points (two of them may be equal) and of three shortest paths that join them, its *sides*. Let `D >= 0` be a whole number. The triangle is *D-thin* if each point of each side has distance at most `D` from some point on one of the other two sides.

**Definition.** `G` is *hyperbolic* if there is one number `D` such that all triangles on its map, however large, are `D`-thin.

A finite group is hyperbolic: take for `D` the largest distance on the map. The definition says something about infinite groups only.

**Does it depend on the letters?** The number `D` does. Whether there is such a number does not: if it exists for one finite set of letters, it exists for each other one. We do not prove this here, and we do not need it (a proof is in [Nothing between n and n²](nothing-between-n-and-n-squared.md)). Below, the letters are chosen once and stay the same, and for `Z^2` we treat all choices at once.

## Two examples

**Trees, with `D = 0`.** The map of a free group with its free letters is a tree. In a tree only one path without turning back leads from one point to another. Take a triangle with the corners `A, B, C`. Walk from `A` to `C` and then from `C` to `B` along the sides, and cancel the places where the walk turns back. What is left is the side from `A` to `B`. So this side runs inside the other two, and the triangle is 0-thin.

**The hyperbolic plane, with `D` replaced by 1.32.** This is where the name comes from. We use two facts about this plane without proof: a triangle has the area `pi - (sum of its angles)`, so always less than `pi`, however long its sides are; and a disc of radius `r` has the area `2 pi (cosh r - 1)`.

Let `p` be a point on one side, and let the other two sides have distance at least `r > 0` from `p`. Draw the open half disc of radius `r` around `p` on the inner side. Go from `p` along a straight line into the triangle. It does not meet the side of `p` again, since two straight lines meet at most once. So it can leave the triangle only through one of the other two sides, and these are at least `r` away. This holds in each direction, so the half disc lies in the triangle. Hence `pi (cosh r - 1) < pi`, so `cosh r < 2` and `r < 1.32`. (The best constant is smaller.)

Groups that fit well into this plane inherit thin triangles. An example is the group of the closed surface with two holes. It has the letters `a, b, c, d` with their inverses and one rule, `a b a^(-1) b^(-1) c d c^(-1) d^(-1) = 1`. Its map is the net of lines of a tiling of the hyperbolic plane by octagons. That it is hyperbolic is a theorem that we only quote here; a proof from this tiling is in [Nothing between n and n²](nothing-between-n-and-n-squared.md).

## One that is not

**The grid.** Let `G = Z^2` with the letters `(±1, 0)` and `(0, ±1)`. Take the corners `(0, 0)`, `(n, 0)`, `(n, n)`. Two sides are straight. For the third side, from `(0, 0)` to `(n, n)`, take the shortest path that goes through `(0, n)`. The point `(0, n)` has distance at least `n` from both straight sides. As `n` can be as large as one likes, no `D` is good for all triangles.

With other letters the map of `Z^2` looks different, but the result is the same. We show this below.

## The theorem

A *piece* of a word is a row of neighbouring letters in it.

**Theorem** (the window). *Suppose that all triangles on the map are `D`-thin. Then each word that is not empty and has the value 1 contains a piece of at most `4D + 2` letters that is not shortest.*

In other words: whoever walks on the map, and at each moment sees only that the last `4D + 2` steps were a shortest path, never comes back to the start.

![A closed walk from 1. The point x is farthest from 1. The points y and z lie N steps before and after x, and the piece between them is a shortest path. A point w on a shortest path from 1 to y is close to x, and so y is farther from 1 than x](thin-triangles-proof.svg)

*Proof.* Let `N = 2D + 1`. Suppose that a word with `L > 0` letters has the value 1 and that all its pieces of at most `2N` letters are shortest. We look for a contradiction. The whole word is not shortest, as the empty word has the same value. So `L > 2N`.

Let the walk start at the point 1. It is closed. Let `x` be a point of the walk that is **farthest from 1**. The first `N` letters are a shortest piece, so after `N` steps the walk has distance `N` from 1. Hence `d(1, x) >= N`. So the walk needs at least `N` steps to get to `x`, and at least `N` steps from `x` back to 1. Let `y` be the point `N` steps before `x`, and `z` the point `N` steps after `x`.

The piece of the walk from `y` to `z` has `2N` letters, so it is a shortest path. We use it as one side of a triangle with the corners `1, y, z`. For the other two sides take any shortest paths from 1 to `y` and from 1 to `z`. The triangle is `D`-thin. So `x` has distance at most `D` from a point `w` on one of these two sides. Let it be the side from 1 to `y`; the other case is the same, with `z` in place of `y`. Then

    d(1, x)  <=  d(1, w) + d(w, x)  <=  d(1, w) + D,

    d(1, y)   =  d(1, w) + d(w, y)  >=  d(1, w) + d(x, y) - d(x, w)  >=  d(1, w) + N - D.

Since `N - D = D + 1`, the point `y` is farther from 1 than `x`. This contradicts the choice of `x`. QED

For a free group with its free letters `D = 0`, and the window has 2 letters. A word of at most 2 letters that is not shortest is there of the form `s s^(-1)`. So the theorem says what we know: a word that is 1 contains a letter next to its inverse.

## What follows

A *rule* is an equation `u = v` between two words that holds in `G`. To use it is to replace `u` by `v`, or `v` by `u`, somewhere in a word. `G` is *the group with the letters `S` and these rules* if each word with the value 1 can be turned into the empty word by using them; the rules `s s^(-1) = 1` are always allowed. (More on this in [Letters and rules](letters-and-rules.md).)

Let `G` be hyperbolic, with the number `D`. Make a list of all words of at most `4D + 2` letters that are not shortest, and write next to each of them a shorter word with the same value. The list is finite. We call its lines `u -> v` *shortcuts*.

**1. The word problem.** *To decide whether a word has the value 1, replace a piece `u` by `v` as long as there is a piece that is on the list. The word has the value 1 exactly if nothing is left at the end.* Indeed a shortcut does not change the value, and by the theorem a word with the value 1 that is not empty still contains a shortcut. Each step makes the word shorter. So a word with `n` letters needs at most `n` steps. This is *Dehn's algorithm*. The theorem says that the list exists. How to find it, if only some rules of `G` are given, is another question, which we leave out.

**2. Finitely many rules.** *`G` is the group with the letters `S` and the finitely many rules `u = v` from the list.* All these rules hold in `G`. And if a word has the value 1 in `G`, then the shortcuts turn it into the empty word, so it is 1 as a consequence of these rules alone. (The rules `s s^(-1) = 1` are on the list.) One says that hyperbolic groups are *finitely presented*.

**3. Few rules for long words.** A word with `n` letters and the value 1 is removed with at most `n` uses of the rules `u v^(-1) = 1`, and each of these rules has at most `8D + 3` letters. One says that the *area* of a closed walk grows at most like its length. In the grid of `Z^2` a square with sides of length `n` has `n^2` cells, and one needs that many uses of the rule `a b a^(-1) b^(-1) = 1` to remove the walk around it ([proof](nothing-between-n-and-n-squared.md)).

**4. `Z^2` is not hyperbolic, whatever the letters are.** *Proof.* Let `S` be a finite set of letters for `Z^2`, with inverses. In `Z^2` we write `+`, and the neutral element is 0; so "has the value 1" means here that the sum is 0. The smallest convex polygon that contains `S` has its centre at 0, since `S` contains `-s` with each `s`; and 0 lies inside it, not on its boundary, since `S` generates `Z^2`. Let `v_1, ..., v_k` be its corners, one after the other around the polygon. They belong to `S`. Take the word

    v_1 v_1 ... v_1   v_2 v_2 ... v_2   ...   v_k v_k ... v_k        (each letter n times).

Its value is `n (v_1 + ... + v_k) = 0`, as corners come in pairs `v, -v`. So this is a closed walk, around a large polygon.

But each piece of at most `n` letters is shortest. Such a piece meets at most two neighbouring blocks, so it consists of `a` letters `v_i` and then `b` letters `v_(i+1)`, where `a` or `b` may be 0. Let `f` be the linear function on the plane that is 1 on the line through `v_i` and `v_(i+1)`. This line contains a side of the polygon and does not go through 0. So `f <= 1` on the whole polygon, and a word with `m` letters has a value at which `f` is at most `m`. At the value of our piece `f` is `a + b`. So no word with fewer than `a + b` letters has this value.

If all triangles were `D`-thin, this would contradict the theorem for `n = 4D + 2`. QED

This is the picture to remember: in `Z^2` one can walk around a large square, and in a small window the walk always looks like a shortest path. In a hyperbolic group this is impossible.

## What else is known

We quote these results without proof. Two other pages prove some of them: the first and the third are in [Nothing between n and n²](nothing-between-n-and-n-squared.md), the last in [Sliding along a road](sliding-along-a-road.md). `[BH]` is the book of Bridson and Haefliger named below. (It calls our triangles *slim*, and uses *thin* for a slightly different condition; if one of the two holds for all triangles with some number, so does the other: Chapter III.H, 1.1, 1.16 and 1.17.)

- **The letters do not matter.** If the triangles are thin for one finite set of letters, they are thin for each other one, with another number `D` ([BH], Chapter III.H, Theorem 1.9). The reason is that paths which are shortest up to constant factors stay close to shortest paths.
- **The converse of 1.** If for some finite list of shortcuts the method in 1 works in `G`, then `G` is hyperbolic ([BH], Chapter III.Γ, Theorem 2.6).
- **The gap below `n^2`.** Let `G` have finitely many rules, and let `A(n)` be the smallest number of uses of rules that suffices for each word with at most `n` letters and the value 1. If `A(n)/n^2` tends to 0, then `G` is hyperbolic, and so `A(n)` is at most a constant times `n`. So nothing lies between `n` and `n^2` (Gromov 1987; full proofs by Olshanskii 1991 and Bowditch 1995; [BH], Chapter III.H, Theorem 2.11).
- **What commutes with an element.** Let `g` be an element of infinite order in a hyperbolic group. The elements that commute with `g` form a group `C`, and there are finitely many `c_1, ..., c_m` in `C` such that each element of `C` is some `c_i g^k`; one says that the powers of `g` have *finite index* in `C` ([BH], Chapter III.Γ, Corollary 3.10). So a hyperbolic group does not contain `Z^2`: there all elements commute with `g = (1, 0)`, but no two of the elements `(0, k)` can share the same `c_i`. If no element of `G` except 1 has finite order, then `C` consists of the powers of one element.

## Where our pages use it

[Section 5.6](book/05-how-far-from-imitable.md) and [Section 8.5](book/08-computing-with-such-groups.md) of the book use 1, 2, the gap and the last fact; the page [The wall at exponent two](new-branches/the-wall-at-exponent-two.md) uses the gap. In Lean, this repository proves that hyperbolic groups are finitely presented, by another way: [HyperbolicFinitePresentation.lean](../GroupApproximation/Algebra/HyperbolicFinitePresentation.lean). Thin triangles are in [HyperbolicSlimTriangles.lean](../GroupApproximation/Algebra/HyperbolicSlimTriangles.lean), where they are called slim. There the near point may lie on any shortest path between the two corners; this changes only the number `D`.

## Where it comes from

M. Dehn solved the word problem for the groups of closed two-sided surfaces with at least two holes in this way (for the torus, with the group `Z^2`, it cannot work, by 4 and the converse of 1): *Transformation der Kurven auf zweiseitigen Flächen*, Mathematische Annalen 72 (1912), 413--421. The general theory is due to M. Gromov, *Hyperbolic groups*, in: Essays in Group Theory, MSRI Publications 8 (1987), 75--263. The definition by thin triangles is often credited to E. Rips. The usual reference is M. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer 1999. There one finds a related theorem for walks that need not be closed (Chapter III.H, Theorem 1.13): if all pieces up to a length of a little more than `8D` are shortest, the walk stays close to a shortest path. For closed walks one triangle is enough. This makes the proof above so short, and the window smaller. The gap: A. Yu. Olshanskii, *Hyperbolicity of groups with subquadratic isoperimetric inequality*, International Journal of Algebra and Computation 1 (1991), 281--289; B. H. Bowditch, *A short proof that a subquadratic isoperimetric inequality implies a linear one*, Michigan Mathematical Journal 42 (1995), 103--107. We looked up the places in the book. The papers we quote from memory and from encyclopedia pages; we have not opened them for this page.

## Who has checked this

One AI agent besides the author read the page. The reader redid the theorem, its proof, the four consequences and the examples by hand, and found no error there. Three sentences outside the proofs were false or inexact (on Dehn's surfaces, on the theorem in the book, and on the Lean definition), and some words were not explained. These repairs are made, in the words that the reader proposed, and nobody has reread them. The reader compared the quoted results with search excerpts only; afterwards the author looked up those from [BH] in the text of the book. No human expert has checked the page.
