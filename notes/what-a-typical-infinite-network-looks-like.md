# What a typical infinite network looks like

Think of an infinite network in which every node has only a few links, and all nodes have equal rights. What should one expect to see? Perhaps something that cannot be broken at one place, like a grid. And perhaps, unlike in a grid, each node can be recognized if one looks far enough. For the networks that finite networks can imitate, the typical one is the opposite:

1. **One cut is enough.** For each finite set of nodes there is a single link such that, if you cut it, this set falls off, in a finite part of the network.
2. **Nothing runs through it.** It contains no path that is infinite in both directions. If you remove finitely many nodes, exactly one infinite part is left.
3. **One link per node is enough.** One can erase links until on average exactly one link per node is left, and all nodes are still connected.
4. **No node is special.** For each node there are other nodes, as far away as you like, that see exactly the same network. One can swap two equal finite parts so that the node moves to such a place, and everything outside the two parts stays where it is.

This page proves all four from one picture. At the end we look at all infinite networks, also those that no finite networks imitate. There the typical one behaves differently: some of its nodes stay in an infinite part, whichever link is cut, and some of its nodes are unique.

![Left: a network drawn as three nested parts. Each part hangs on the rest by one red link, and inside the parts there are more red links of this kind. The links that are not red are solid or dashed; without the dashed ones there are 24 nodes and 24 links, counting the link that leads out. Right: a line of stations. At each station two equal finite parts hang on one node s. Swapping the two parts of one station moves the node x to its double and leaves all other stations fixed](what-a-typical-infinite-network-looks-like.svg)

*Left: a typical network that finite networks can imitate, as far as one can draw it. Right: the network that is used in the proof. It is close to a given network, but it is not typical itself, since a line runs through it.*

## The words

Fix a number `d >= 3`. A *network* is a connected graph in which each node has at most `d` neighbours. We look at it from one of its nodes, the *root* `o`. Write `B(o, R)` for the part of the network up to distance `R` from the root, with all links between its nodes. We call it the picture of radius `R`. For given `R` there are only finitely many pictures.

*Random networks.* A random network is a random choice of a network with a root. It is given by the probability of each picture of each radius. For example, a finite network `H` becomes random when we choose its root at random, each node with the same probability. Call this random network `mu_H`. In an infinite network one cannot choose a node like this. But one can take limits: `mu` is the *limit* of finite networks `H_1, H_2, ...` if for every picture its probability converges to its probability in `mu` (I. Benjamini and O. Schramm). For example, long cycles converge to the infinite path, and large square grids to the infinite grid. **The networks that finite networks can imitate** are these limits. Let `S` be the set of all such limits that are infinite networks with probability 1.

*Typical.* Two members of `S` are close if all pictures up to a large radius have almost the same probabilities in both. A set of members of `S` is *open* if with each member it contains all others that are close enough to it, and *dense* if it has members as close as you like to every member of `S`. Baire's theorem says that countably many sets that are open and dense have a dense set in common. It applies because `S` is a compact metric space. (From each sequence of random networks one can choose a subsequence for which the probabilities of all pictures converge. And "some node has distance `R` from the root" can be seen in a picture, so limits of infinite networks are infinite. And limits of limits are limits.) A property is *typical* if it holds for all members of such a common set. So countably many typical properties always hold together.

Two things should not be mixed up. A member `mu` of `S` is itself a lottery that picks a network, and "with probability 1" speaks about this lottery. But no lottery picks `mu`. "Typical" is a statement about closeness, not about probability.

## The theorem

A *swap* is a symmetry of the network that moves only finitely many nodes and gives the identity when it is done twice.

**Theorem.** For a typical `mu` in `S` the following holds with probability 1 for every node `x` and every number `n`.

- (a) There is a link such that, when it is cut, `x` and all nodes up to distance `n` from `x` are in a finite part.
- (b) There is a swap that moves `x` to a node at distance at least `n` from `x`.

## The proof

**Step 1: conditions that can be seen in a picture.** For `n < R` let `J(n, R)` be the following condition on a network with root `o`: (a) and (b) hold for `x = o` and `n`, with a finite part all of whose nodes have distance less than `R` from `o`, and with a swap that fixes all nodes at distance `R` or more. Whether it holds is seen in `B(o, R)`, because all links at the nodes with distance less than `R` are in this picture. So its probability `P(J(n, R))` is a sum of probabilities of pictures. So for all `n` and `k` the set

    O(n, k) = { mu in S : P(J(n, R)) > 1 - 1/k for some R }

is open.

**Step 2: these sets are dense.** Let `mu` be in `S`, the limit of `mu_H` for a sequence of finite networks `H`. The number `N` of nodes of `H` tends to infinity: for each `R` the probability that some node has distance `R` from the root tends to 1. We change `H` as little as possible, so that it becomes infinite and has the property that we want.

Choose a link `ab` of `H` and put a new node `t` on it, so that `a - b` becomes `a - t - b`. Take infinitely many *stations*, one for each whole number. A station consists of two copies of this changed `H`, a node `s` that is joined to the node `t` of both copies, and a node `w` that is joined to `s`. Join the nodes `w` of neighbouring stations. This is the right part of the picture. The new nodes `t`, `s`, `w` have three neighbours each, and `a` and `b` have as many as before. Choose the root at random among the `2N + 4` nodes of one station. Call this random network `nu`.

- *`nu` is in `S`.* Close `q` stations to a ring instead of a line. This is a finite network, and with a random root it has the same pictures of radius `R` as `nu`, as soon as `q > 2R + 1`.
- *`nu` is close to `mu`.* Let `C(R)` be the largest possible number of nodes in a picture of radius `R`. If the root is an old node with distance more than `R` from `a` and `b`, then it sees the same picture of radius `R` as in `H`, because every way to a new node goes through `a` or `b`. In `H` at most `2 C(R)` nodes are nearer. So the probabilities of the pictures of radius `R` differ for `nu` and `mu_H` by at most `4/(2N + 4) + 2 C(R)/N`. This tends to 0.
- *`nu` is in `O(n, k)` if `N` is large.* Let the root `x` be in one of the two copies, with distance at least `n` from `t`. Cut the link between `t` and `s`. Then this copy falls off, and it contains all nodes up to distance `n` from `x`. This is (a). Now swap the two copies of the station. Then `x` goes to its double `x'`. Every way from `x` to `x'` goes through `t`, `s` and the double of `t`, so the distance is `2 dist(x, t) + 2`, which is more than `n`. This is (b). The nodes that we excluded are `s`, `w` and at most `2 C(n)` nodes in the two copies. All nodes that play a role have distance at most `2N + 2` from `x`. So `P(J(n, R)) >= 1 - (2 C(n) + 2)/(2N + 4)` for `R = 2N + 5`.

So there are members of `O(n, k)` as close to `mu` as we like.

**Step 3: all nodes at once.** Let `mu` be in all the sets `O(n, k)`. By Baire's theorem this is typical. Fix `n`. The condition `J(n, R)` becomes weaker when `R` grows, so `P(J(n, R))` tends to 1 for `R -> infinity`. Now fix a number `r`, and ask for the probability that `J(n, R)` fails at some node with distance at most `r` from the root. It is at most `C(r)` times the probability that it fails at the root. For a finite network with a random root this is counting: each node at which the condition fails has at most `C(r)` nodes up to distance `r`. For `mu` it follows by taking the limit, because all this is seen in the picture of radius `R + r`. For `R -> infinity` the bound tends to 0. So with probability 1 every node up to distance `r` from the root satisfies `J(n, R)` for some `R`. This holds for all `r` and `n`. QED

## What follows

A *path* never visits a node twice. In an infinite connected network in which every node has finitely many neighbours, an infinite path begins at each node: among the first steps there is one from which infinitely many nodes can be reached by shortest ways, and so on.

**Nothing runs through the network.** Suppose that a path is infinite in both directions, and let `x` be a node on it. Cut a link as in (a), so that `x` is in a finite part. The path uses this link at most once, and so one of its two halves that begin at `x` does not use it, and stays in the finite part for ever. This is impossible.

**It has one end.** After the removal of finitely many nodes only finitely many parts are left, so at least one is infinite. If there were two infinite parts, one could go from far out in one of them to far out in the other, and get a path that is infinite in both directions.

**One link per node is enough.** Call a link *red* if a finite part falls off when it is cut. Take all red links away. What is left falls into finite pieces: a piece that contains `x` cannot get out of a finite part that contains `x`. In each piece erase links, one after the other, until no closed circuit is left but the piece is still connected. (Which ones? Give each link a random number, and always erase the link with the largest number in some closed circuit. So no node is preferred.) Then put the red links back. No red link is in a closed circuit. So the result is a tree `T` that contains all nodes. From each node an infinite path starts in `T`, and all these paths begin with the same link, since two different beginnings would give a path that is infinite in both directions. So *each node has exactly one link that leads to infinity.* And each link `xy` of `T` is this link for exactly one of its two ends: when it is cut, one of the two sides is finite and the other one is infinite, and it leads to infinity from the end on the finite side. So a finite part with `M` nodes that hangs on one link contains exactly `M` links of `T`, if we count this link. These parts grow until they contain everything.

In a random network one can also say it with averages. Each link belongs half to each of its two ends. So the average number of links per node is half the expected number of links at the root. Let each node send 1/2 to both ends of its link to infinity. Then each node sends 1 and receives half the number of its links in `T`. In a limit of finite networks all nodes have equal rights: *by such a rule the root receives on average as much as it sends.* (In a finite network with a random root this is clear, since everything that is sent is also received. For a limit one first forbids to send further than some distance.) So the average number of links per node is exactly 1.

## All infinite networks

There are infinite random networks that are not limits of finite ones, although all nodes have equal rights in them. (The exact word is *unimodular*, and it means just the sentence in italics above, for all such rules.) That there are such networks was first shown by L. Bowen, M. Chapman, A. Lubotzky and T. Vidick, [arXiv:2408.00110](https://arxiv.org/abs/2408.00110), together with Bowen, Chapman and Vidick, [arXiv:2501.00173](https://arxiv.org/abs/2501.00173). Others come from groups that finite permutations cannot imitate, for example from Brin's group `2V`. [Such networks are even typical](../research/typical-infinite-networks-have-no-finite-models.md) among all infinite networks with equal rights. What does a typical one look like now?

Some things remain. [It still has one end](../research/what-a-typical-infinite-network-looks-like.md), and for each `eps > 0` one can still erase links until at most `1 + eps` links per node are left. But the rest turns around ([proof](../research/typical-networks-doubles-or-unique-vertices.md)). For a typical infinite network, each of the following holds for the root with positive probability, and with probability 1 for infinitely many nodes:

- **The node stays in an infinite part, whichever link is cut.** The reason is short. Suppose that each node is in a finite part that hangs on one link. Then these parts grow until they contain everything. Take the largest ones with at most `M` nodes, and cut all links that are not inside one of them. For large `M` almost every node is in one of them together with all its neighbours, so very few links are cut, and the network is a limit of these finite parts. In the same way one sees that there are paths that are infinite in both directions.
- **The node is unique.** No other node sees the same network, and every symmetry leaves it where it is. The idea: a symmetry that fixes a node can only move its neighbours at places where the network looks symmetric in a small picture. There are networks without such places that are not limits of finite ones. Now take any random network, and mix: with a small probability choose a network without such places, otherwise the given one. In everything close to this mixture there must be infinite regions without such places. Otherwise one could cut at these places, only finite parts would be left, and the network that we mixed in would be a limit of finite ones. In these regions a symmetry is determined by what it does with one node, and then a few random marks destroy it.

So this is what one loses if one looks only at networks with finite models: in the typical one of these no node is special, and in the typical one of all some nodes are.

**Can one notice the difference from inside?** Suppose that you stand at a random node. Either the network was drawn from a random infinite network that you know, or it is a finite network, chosen by an opponent who knows your rule. You may look around up to some distance, and then you have to decide. If finite networks can imitate the infinite one, no rule is better than guessing: the two errors add up to at least 1. For a typical one among all infinite networks, both errors can be made as small as you like by looking further. But no speed that is fixed in advance holds. This is proved on [another page](new-branches/can-a-traveller-find-out-that-the-world-is-infinite.md).

**Trees** are different again. A typical infinite random *tree* has infinitely many ends, no link can be erased, and it has more than one link per node. The nodes that no single link cuts off form its core, and [each symmetry fixes every node of the core](../research/symmetries-of-typical-random-networks.md). There is no contradiction: infinite trees are a small part of all networks, and what is typical in a small part need not be typical in the whole.

**What we do not know.** Take a typical infinite network, among all with equal rights. Is each of its symmetries a limit of symmetries that move only finitely many nodes? In other words: for each symmetry and each finite set of nodes, is there a symmetry that does the same on this set and moves only finitely many nodes? For a typical member of `S` this is true: a symmetry carries a finite part that hangs on one link to another such part, and if the two meet, they are equal, because they have the same number of nodes. So one can do the same as the symmetry inside this part, and nothing outside.

**The group of all symmetries** is known better than its elements. [It is amenable for every typical infinite network](../research/typical-networks-have-amenable-symmetry-groups.md), for two different reasons. In `S` it is an increasing union of compact groups. Among all networks it is compact, since all symmetries fix a unique node. If each node has at most three links, it is made of groups of order 2 only.

**Four networks that people really use** are treated in [a table with one line of reason each](../research/symmetries-of-four-well-known-random-networks.md). The infinite planar triangulation has no symmetry. Critical branching trees that are kept infinite, a random cut of a grid, and a sparse random graph seen from a node have infinitely many symmetries, but no node can be moved arbitrarily far. Two questions decide this. Is there a landmark at every scale, that is, a pattern that occurs only once in a large neighbourhood? Then nothing moves far. Are there twins, small parts that can be exchanged? Then there are infinitely many symmetries.

## Where it comes from

The statements, with all details, are on the pages of the claim graph that are linked above. The expectation that random objects have no symmetries is called Tutte's principle by V. Kaimanovich, [arXiv:1512.08479](https://arxiv.org/abs/1512.08479). Random networks in which all nodes have equal rights are studied by D. Aldous and R. Lyons, [arXiv:math/0603062](https://arxiv.org/abs/math/0603062). For networks whose links carry labels, L. Bowen, [arXiv:1204.5939](https://arxiv.org/abs/1204.5939), showed that those without symmetries are dense. We found no earlier statement of the theorem. Mostly excerpts were read, and no priority is claimed.

## Who has checked this

One AI agent besides the author read this page twice. The first version had another main theorem, without the single link. The reader found the proof correct with all its constants, and remarked that the same construction gives a single link. This is now part (a) of the theorem. In the second version the reader found the theorem and its proof correct. The proof of "one link per node" had a gap: in an infinite network it does not follow from counting that the average is 1, one needs equal rights. This and all other remarks are repaired, and nobody has read the repairs again. The statements on all infinite networks are proved on the page of the claim graph, which another AI agent read. No human expert has checked anything here.
