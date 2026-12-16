# How tiles tell you what a group cannot be

Take a few points and call them a shape. Can copies of the shape fill the whole world, without gaps and without overlaps? If not, how many points must you add before it works? The answer says something about the world. In some worlds a few extra points are always enough. In others the number of points must grow at least like a square. This page tells what we found when we compared worlds in this way.

![A shape that tiles, four marks that measure every distance, and two ways to grow](cheap-and-expensive.svg)

## Shapes that tile

Start with the whole numbers. The shape {0, 1, 4, 5} fills them. One copy covers 0, 1, 4, 5. A second copy, moved by 2, covers 2, 3, 6, 7. Together they cover 0 to 7, and then everything repeats. Such a shape is called a *tile*.

The world need not be a line. It can be any *group*: a collection of moves that can be carried out one after the other and undone. The shifts of a line form a group, and they are nothing but the whole numbers. Other groups consist of turns, reflections or rearrangements. A shape is then a finite set of moves. To copy it, follow each of its moves by one and the same extra move.

Our question is about cost. Somebody gives you m points, however scattered. How many points does the smallest tile around them have, in the worst case?

## Four marks, two worlds

Mark the numbers 0, 1, 4 and 6. These four marks measure every distance from 1 to 6. So two copies of any shape that contains them must start at least 7 steps apart, or they would overlap. Copies that start at most once in 7 steps can fill the line only if each of them has at least 7 points. So these four marks force a tile of 7 points or more.

With more marks this gets worse. The 7 marks 0, 1, 2, 3, 7, 11, 15 measure every distance up to 15, so they force at least 16 points. In the same way m well-chosen marks force at least about m²/4 points. (The true cost on the line is even larger.)

Now go to a *free group*. Its elements are all words in two letters a and b and their inverses, and at every step it branches like a tree. Take the words with 0, 1, 4 and 6 letters a: the same four marks. In this group one extra element is always enough, for every shape. So these four words lie in a tile of 5 elements. (This is due to MacManus and Mineh, after an idea of Akhmedov.)

What makes the difference? On the line we used shares: "at most one number in 7". Groups in which one can give every set a share, so that the share does not change when the set is moved, are called *amenable*. The free group is not amenable. There an extra element can send its copies off into branches where nothing else has been yet.

## What cheap tiles rule out

Let us call tiles in a group *cheap* if their cost does not keep up with any fixed multiple of m², and *expensive* otherwise. This gives a test: if tiles in a group are cheap, the group cannot be of certain kinds.

- **It is not amenable,** if it has a move that never returns to the start, however often it is repeated. In an amenable group with such a move the cost is at least m²/4.
- **It has no infinite amenable part that looks the same from every point of the group.** A *part* is a smaller group inside the group. The exact words are "infinite amenable normal subgroup". One exotic case is left open here. We know no group of that kind.
- **It is C\*-simple,** if it is countable and no move ever returns to the start, except the trivial move, which changes nothing. C\*-simple is a word from another part of mathematics. From a group one can build a certain algebra of operators. The group is C\*-simple if every map from this algebra to another one of its kind loses either nothing or everything.

Why should tiles know about such an algebra? A theorem of Kennedy makes the link. It says that a countable group fails to be C\*-simple exactly if it has an amenable part with the following property: from whichever point of the group one looks at this part, it contains at least one of finitely many fixed moves, none of them trivial. This property also makes tiles expensive, as long as those moves never return to the start.

## A wild group with cheap tiles

Take the Cantor set, the dust that remains if one removes the middle third of a segment again and again. Cut it into finitely many blocks, stretch or shrink them, and put them back in another order. All these moves together form Thompson's group V. It is infinite, and it contains a copy of every finite group.

**In V any m moves lie in a tile with at most 3m − 2 moves.** The best bound we had before was 3^(m−1). For ten moves this is 19 683, and now it is 28. The same bound holds in every larger group of continuous reversible maps of the Cantor set, whatever else one adds.

The proof cuts the Cantor set into rooms and gives each room two small doors. Each added move has one door of its own. It squeezes every room, without this door, into a tiny spot, and stretches the door over all the rest. Seen from different places in the group, rooms and doors have different sizes. At each place we use only a move whose door looks smaller there than the rest of every room. There is always one: take the room that looks smallest, and in it the door that looks smaller.

## Our first guess was wrong

We had asked: are tiles cheap in every group that has no infinite amenable part of the kind that looks the same from every point? All our examples said yes. The answer is no.

Draw a tree in the plane in which three edges meet at every point. Take all symmetries of the tree that keep the clockwise order of the three edges at all but finitely many points. In this group only the trivial part is amenable and looks the same from every point. But its tiles are expensive: the cost is at least m²/64.

The reason is an amenable part that does change its look, but cannot get away. Fix one point of the tree, and consider all symmetries in the group that leave it where it is. They form an amenable part. Now choose two separate branches of the tree. For each of them there is an infinite family of symmetries that move only points of this branch. Wherever a symmetry of the whole tree carries the two branches, the fixed point is outside one of them. So one of the two families, carried along, always lies in the amenable part. That is enough to make tiles expensive.

Adrien Le Boudec had used this group in 2015 to answer another question. It was among the first groups that are not C\*-simple although they have no nontrivial amenable part that looks the same from every point. So the better question seems to be: **are tiles cheap in every countable C\*-simple group?** We do not know.

## A famous question next door

Thompson's group F is a relative of V. Its moves keep the order of the points on a segment. Whether F is amenable was a famous question for more than forty years. Now there is a proof by OpenAI, dated 23 September 2026, that F is not amenable ([paper](https://github.com/openai/math/tree/main/preprints/Thompsons-group-F-is-nonamenable-September-23-2026), together with a proof that a computer can check).

There is a third relative, Thompson's group T, whose moves act on a circle. Before we knew of that proof we had shown: if F is amenable, then tiles in T are expensive, and cost at least m²/16. So one tile in T, containing certain moves and small enough, would have shown that F is not amenable. This detour is no longer needed. And since F is not amenable, our statement tells us nothing about the tiles in T.

What remains is a question about tiles: **are tiles cheap in Thompson's group T?** It is C\*-simple, for the very reason that F is not amenable. So if the answer to the question of the last section is yes, tiles in T are cheap. We do not know.

*An earlier version of this page called the question about F open. That was our mistake.*

## What is proved, what is open, and where

| Statement | Page |
|---|---|
| Proved: at most 3m − 2 in V, and in every larger group of continuous reversible maps of the Cantor set | [groups-containing-v-have-linear-tile-cost](../../research/groups-containing-v-have-linear-tile-cost.md) |
| Proved: C\*-simplicity, the group of the tree, the statement about F and T | [amenable-confined-subgroups-make-tiles-expensive](../../research/amenable-confined-subgroups-make-tiles-expensive.md) |
| Proved, up to the exotic case: amenable parts that look the same from every point | [wreath-products-with-free-groups-have-cheap-tiles](../../research/wreath-products-with-free-groups-have-cheap-tiles.md), part 4 |
| Open: tiles in C\*-simple groups. Also a table of all costs that we know | [how-large-must-a-tile-be](../../research/how-large-must-a-tile-be.md) |
| Open since 1980: is there a tile around every finite shape, in every group? | [every-group-is-monotileable](../../research/every-group-is-monotileable.md) |

**How sure is this?** The proofs were written by AI agents. For each of the three pages with proofs, another AI agent that had not seen it before read it step by step. The first and the third were found correct. On the second the reader asked for four small repairs, and found it correct after they were made. Two later additions to the third page, one of them about the exotic case, have not had such a reading. No human expert has reviewed any of this yet. We found no earlier statement on the cost of tiles in V, or on tiles and C\*-simplicity, but we searched only briefly.

**Whose ideas.** One extra element in free groups and in many similar groups: Akhmedov, and MacManus and Mineh ([arXiv 2401.09545](https://arxiv.org/abs/2401.09545)). C\*-simplicity in terms of amenable parts: Kennedy ([arXiv 1509.01870](https://arxiv.org/abs/1509.01870)). The group of the tree: Le Boudec ([arXiv 1507.03452](https://arxiv.org/abs/1507.03452)). The trick with two separate places, for F and T: Haagerup and Olesen ([arXiv 1609.05086](https://arxiv.org/abs/1609.05086)).
