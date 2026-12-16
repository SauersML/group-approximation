# Rooms and doors: Britton's lemma and the tree behind it

Nothing on this page is claimed to be new. It proves two classical facts that our pages use again and again, with one house and no normal forms.

![Left: one room, a copy of G, with its out-doors on the right and its in-doors on the left. Middle: rooms joined by doors form a tree, and a word without a pinch is a walk that never turns back. Right: a pinch is a walk that leaves a room through the door by which it came. Far right: for two groups with a common subgroup there are rooms of two kinds with common doors, and each factor leads to another door of the same room](rooms-and-doors.svg)

## The statement

Let `G` be a group with two subgroups `A` and `B`, and let `a -> a'` be an isomorphism from `A` to `B`. Add one new letter `t` and the rules

    t a t^(-1) = a'        for all a in A.

The new group is called the *HNN extension* `G*`. Its elements are words `g_0 t^(±1) g_1 t^(±1) ... t^(±1) g_n` with all `g_i` in `G`. A *pinch* is a piece `t a t^(-1)` with `a` in `A`, or `t^(-1) b t` with `b` in `B`. By the rules one can replace a pinch by an element of `G`, which removes two letters `t`.

**Theorem** (Britton's lemma). A word with at least one `t` and without a pinch is not 1 in `G*`. And different elements of `G` stay different in `G*`.

So one can decide whether a word is 1, provided that one can compute in `G` and see whether an element is 1, decide whether an element lies in `A` or in `B`, and compute `a'` from `a` and `a` from `a'`: remove pinches as long as there are any, and look at what is left.

## The house

A *room* is a copy of `G`. The group `G` acts in it by multiplication from the left. The sets `Ax` are the *out-doors* of the room, and the sets `By` are its *in-doors*. So each point of a room lies in exactly one out-door and in exactly one in-door. An out-door and an in-door always count as two different doors, even if they are the same set.

To *join* an out-door of one room to an in-door of another room, choose a point `x` in the first and a point `y` in the second (any choice will do), and put `t(ax) = a'y` for all `a` in `A`. This is a bijection from `Ax` to `By`, and it satisfies

    t(ap) = a' t(p)        for all a in A and all points p of the door.        (1)

Start with one room. Join each of its doors to a door of the other kind in a new room, one new room for each door. Do the same with all doors of the new rooms that are still free, and so on for ever. In the end each door is joined to exactly one other door. So `t` is a bijection of the set `X` of all points, and (1) holds everywhere. This says that `t a t^(-1)` and `a'` act on `X` in the same way. **So the whole group `G*` acts on `X`** ([why it is enough to check the rules](letters-and-rules.md))**.**

**The rooms form a tree.** Draw a line between two rooms if they are joined. The picture is connected. It has no closed circuit: the newest room of a circuit would be joined to two rooms that are not newer, but each room is joined to at most one such room, the one for which it was built, and through one door only. For the same reason no room is joined to itself, and no two rooms are joined twice.

## The proof

*Elements of `G`.* If `g` is not 1, then `g` moves each point of a room. So `g` is not 1 in `G*`.

*Words with `t`.* Take a word without a pinch, with at least one `t`, and any point of the house. Apply the letters one after the other, from right to left. A letter from `G` moves the point inside its room. The letter `t` takes it through an out-door into the next room, where it arrives in an in-door. The letter `t^(-1)` takes it through an in-door, and it arrives in an out-door. So the word is a walk from room to room.

**The walk never turns back.** To turn back means to leave a room through the door by which one came. Suppose that the point came by `t`. Then it is at a point `y` of the in-door `By`. The next letter `g` of `G` moves it to `gy`.

- If the next step is `t`, it leaves through an out-door, and this is another door.
- If the next step is `t^(-1)`, it leaves through the in-door `Bgy`. This is the door `By` only if `g` is in `B`. But then `t^(-1) g t` is a pinch.

If the point came by `t^(-1)`, the same holds with `A` in place of `B`, and with the pinch `t g t^(-1)`.

In a tree a walk that never turns back never returns: at the first return to a room it would have closed a circuit. So at the end the point is in another room than at the start, and the word is not 1. QED

## The house is the group

*Only 1 fixes a point.* Remove all pinches from a word that fixes a point. By the proof no `t` is left, so it is an element of `G` that fixes a point, and this is 1. *Each point can be reached from each other point,* since `G` reaches the whole room and `t^(±1)` goes through each door. So after the choice of one point `o` the elements `w` of `G*` correspond to the points `w o` of the house. The rooms are the sets `Gw`, and the out-doors are the sets `Aw`, each joined to the in-door `tAw = Btw`.

Now let `G*` act on itself by multiplication from the right. This respects rooms, doors and the direction of each door. **So `G*` acts on the tree, no element exchanges the two ends of a line, the elements that fix a room form a conjugate of `G`, and those that fix a line form a conjugate of `A`.** Indeed `Gwh = Gw` means that `h` is in `w^(-1) G w`. An element that fixes a line keeps its direction, so it fixes its out-door, and `Awh = Aw` means that `h` is in `w^(-1) A w`. This is the Bass-Serre tree (often written with the sets `wG` instead of `Gw`).

**A finite subgroup of `G*` lies in a conjugate of `G`.** *Proof.* It moves a given room to finitely many rooms only. Take the smallest subtree that contains these. It is finite, and the subgroup maps it to itself. If it has more than two rooms, cut off all rooms that have only one line in it, and repeat. In the end one room is left, or two rooms with one line, and no element exchanges these two. So the subgroup fixes a room. QED In particular, if `G` has no elements of finite order except 1, then `G*` has none either.

**What the walk still knows.** If two words without a pinch are equal in `G*`, they lead from the same room to the same room, so they are the same walk, because in a tree only one walk that never turns back leads from one room to another. So they have the same number of letters `t`, with the same exponents in the same order.

**Several letters.** For letters `t_1, t_2, ...`, each with its own subgroups `A_i` and `B_i` and its own isomorphism, each room gets out-doors and in-doors for each letter. Doors are joined only if they belong to the same letter, and doors of different letters count as different. A pinch is now `t_i a t_i^(-1)` with `a` in `A_i`, or `t_i^(-1) b t_i` with `b` in `B_i`. Nothing else changes.

## Two groups with a common subgroup

Let `G` and `H` be groups with a common subgroup `C`, and let `P` be the group generated by both, with no other rules than those of `G` and of `H` (the *amalgam* `G *_C H`).

**Theorem.** A product `x_1 x_2 ... x_n`, `n >= 1`, whose factors are in turn from `G` but not in `C` and from `H` but not in `C`, is not 1 in `P`. And different elements of `G`, or of `H`, stay different in `P`.

*Proof.* Now there are two kinds of rooms, copies of `G` and copies of `H`, and the doors of a room are its sets `Cx`. To join a door `Cx` of a `G`-room to a door `Cy` of an `H`-room means to glue `cx` to `cy` for all `c` in `C`. Build the house as before. In the end each point lies in exactly one `G`-room and in exactly one `H`-room. So `G` and `H` both act on all points, and the elements of `C` act in the same way in both roles. So `P` acts. As before, the rooms form a tree, whose lines are the glued doors.

A point always stands in a door. A factor from `G` that is not in `C` moves it to another door of the same `G`-room, and a factor from `H` that is not in `C` moves it to another door of the same `H`-room. Since the factors are in turn from `G` and from `H`, the point crosses in turn a `G`-room and an `H`-room. So the doors in which it stands are, one after the other, the lines of a walk that never turns back (the picture on the far right). In a tree such a walk never returns to a room, so it uses no line twice. So at the end the point stands in another door than at the start. An element of `G` or `H` other than 1 moves every point. QED

## Where it comes from

These references are from memory and from search excerpts; we have not opened the old papers. The extension is from G. Higman, B. H. Neumann and H. Neumann (1949), who proved that `G` stays inside. The lemma is due to J. L. Britton: in a first form in 1957, and in *The word problem*, Annals of Mathematics 77 (1963), according to [a history of one-relator groups](https://arxiv.org/abs/2501.18306). The theorem on two groups goes back to O. Schreier (1927). The tree is from the theory of H. Bass and J.-P. Serre (*Trees*, 1980). The graph of rooms for an action of `G` with a partly defined `t`, and its completion to a tree, are in [Fima, Le Maître, Moon and Stalder](https://arxiv.org/abs/2003.11116), so the idea of this proof is known as well. Both theorems are also proved by machine in Lean's library Mathlib, in the files `GroupTheory/HNNExtension` and `GroupTheory/PushoutI`.

## Who has checked this

One AI agent besides the author read the page. The reader found both theorems and their proofs correct, one side remark false without further assumptions (for example, that one can decide membership in `A` and in `B`), and some reasons missing. These repairs are made. The same reader has reread them once and asked for a few last changes, which are made too. A small program built the house for the group of permutations of four things with two subgroups of order 3: none of about 16,000 random words without a pinch came back to its first room. No human expert has checked the page.
