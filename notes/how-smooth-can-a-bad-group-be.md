# How smooth can a group without matrix pictures be?

Some groups cannot be imitated by finite matrices, not even roughly: they are *not hyperlinear*. How tame can such a group look? One way to be tame is to act on an interval by smooth maps. This page says what we know, step by step from rough to smooth.

## The ladder

| The group acts faithfully on `[0,1]` by | Can it fail to be hyperlinear? |
|---|---|
| continuous increasing maps | **yes**: [a group with eight generators](../research/locally-indicable-not-hyperlinear-from-a-free-group-proof.md) |
| C^1 maps (the derivative exists and is continuous, also for the inverse) | **open** |
| C^2 maps, or smoother | open |
| maps with finitely many linear or projective pieces | open; our method [cannot reach them](../research/piecewise-projective-groups-have-no-infinite-hotel.md) |

The first step of the ladder is about order only: a countable group acts in this way exactly if it can be ordered from one side. From the second step on, derivatives matter. Smoothness is a fine scale: Kim and Koberda ([arXiv:1711.05589](https://arxiv.org/abs/1711.05589)) show that for every real number `a >= 1` some finitely generated group acts with smoothness `a` and not better (we read an excerpt).

A warning from Thompson's group `F`: it is given by maps with corners, and still it is isomorphic to a group of infinitely smooth maps (Ghys and Sergiescu). So corners in one picture of a group prove nothing about the group.

## What smoothness demands

Our examples come from [one criterion](../research/nonhyperlinear-by-copies-of-a-perfect-group.md). Think of a hotel. A group `A` works in the hotel, there is a copy of its work in each of infinitely many rooms, and one move does the same thing in all rooms at once. Suppose that all this happens inside a group of C^1 maps of `[0,1]`. A fixed point of a map is *neutral* if the derivative there is 1, and *hyperbolic* if not.

1. **The guests are neutral.** Every element of `A` has derivative 1 at each of its fixed points. *Why:* copies have the same derivatives at corresponding fixed points. If one guest had a fixed point with derivative 2, the move that works in all rooms would have infinitely many of them. They accumulate somewhere, and there the derivative is 1. ([Theorem A](../research/smooth-hotels-copy-only-neutral-elements.md))
2. **The building is not neutral.** Together with the map that carries the whole hotel into one of its rooms, the guests generate a group in which some element has a hyperbolic fixed point. *Why:* the hotel sits inside itself, and so on without end. In `n` steps this gives `2^n` disjoint intervals. If every map were neutral, the intervals would shrink more slowly than every exponential, and `2^n` of them would not fit into `[0,1]`. ([Theorem E](../research/towers-force-hyperbolic-fixed-points.md))
3. **It cannot be slow.** Whenever such a group acts on a totally ordered set, preserves the order, and its central element `c` moves a point, some orbit grows exponentially. *This closes a door:* Kim, Matte Bon, de la Salle and Triestino ([arXiv:2410.02614](https://arxiv.org/abs/2410.02614)) turn every action that preserves an order, and in which all orbits are slow, into a C^1 action. No group that satisfies our criterion can be made smooth in this way with `c` still moving a point. ([Theorem C](../research/smooth-hotels-copy-only-neutral-elements.md))
4. **Two of our three ordered examples are not smooth.** In every C^1 action on `[0,1]` of the two groups built from Thompson's groups the central element does nothing. In one of them `A` is finitely generated and perfect (equal to its own commutator subgroup), and a finitely generated group of C^1 maps of `[0,1]` is never perfect, unless it is trivial (Thurston). In the other one `A` contains Thompson's group `F`. If `F` acts with neutral fixed points only, all its commutators act trivially, and this forces `c` to act trivially. ([Corollary 3](../research/towers-force-hyperbolic-fixed-points.md))

Items 1 to 3 are conditions, not a contradiction. We know no group of C^1 maps of `[0,1]` that satisfies the criterion with `c != 1`, and no proof that there is none.

## What is open

- **The main question.** Is there a group of C^1 diffeomorphisms of `[0,1]` that is not hyperlinear, or not sofic? In this repository and in one web search we found neither an answer nor a place that asks.
- **The remaining example.** Does the group with eight generators have a C^1 action on `[0,1]` in which `c` moves a point? By items 1 and 2 the five generators of `A` would have to be neutral, and the group could not be.
- **A smaller question, needed for any example by this method.** Is there a finitely generated group `A != 1` of C^1 diffeomorphisms of `[0,1]`, all of whose fixed points are neutral, that contains in its commutator subgroup infinitely many commuting copies of itself, and for each of its generators one element that acts in all copies at once?
- **C^2.** For two commuting C^2 maps Kopell's lemma is much stronger than anything we used. We expect an obstacle there and have not proved one.

## How sure is this?

Theorems A to E and their corollaries were proved by hand by an AI agent and read by other AI agents; the reviews say who read what. No human expert has read them, and they are not in Lean. (That there is a left-orderable group with eight generators that is not hyperlinear is proved in Lean, as the page of the example says.) Parts are close to known results: to Hurder and Langevin in item 2 (exponential growth of derivatives gives a hyperbolic fixed point), and to Brum, Matte Bon, Rivas and Triestino ([arXiv:2104.14678](https://arxiv.org/abs/2104.14678)) for Thompson's group `F`. We say "we found no earlier source" and not "new".
