# How smooth can a group without matrix pictures be?

Some groups cannot be imitated by finite matrices, not even roughly: they are *not hyperlinear*. How tame can such a group look? One way to be tame is to act on an interval by smooth maps. This page says what we know, step by step from rough to smooth.

## The ladder

| The group acts faithfully on `[0,1]` by | Can it fail to be hyperlinear? |
|---|---|
| continuous increasing maps | **yes**: [a group with eight generators](../research/locally-indicable-not-hyperlinear-from-a-free-group-proof.md) |
| C^1 maps (the derivative exists and is continuous, also for the inverse) | **open**; [none](../research/row-hotels-with-commuting-switches-are-not-smooth.md) of [our three ordered examples](../research/towers-force-hyperbolic-fixed-points.md) acts in this way |
| C^1 maps whose derivative satisfies a Hölder condition (explained below), for example C^2 maps | open; our method [cannot reach them](../research/independent-switches-exclude-hoelder-derivatives.md) |
| maps with finitely many linear or projective pieces | open; our method [cannot reach them](../research/piecewise-projective-groups-have-no-infinite-hotel.md) |

A *Hölder condition* with exponent `a > 0` for the derivative of `g` means `|g'(y) - g'(z)| <= C |y - z|^a` for all points `y, z`, with a constant `C` that depends on `g`. For `a = 1` all C^2 maps satisfy it; the smaller `a`, the weaker the condition.

The first step of the ladder is about order only: a countable group acts in this way exactly if it can be ordered from one side. From the second step on, derivatives matter. Smoothness is a fine scale: Kim and Koberda ([arXiv:1711.05589](https://arxiv.org/abs/1711.05589)) show that for every real number `a >= 1` some finitely generated group acts with smoothness `a` and not better (we read an excerpt).

A warning from Thompson's group `F`: it is given by maps with corners, and still it is isomorphic to a group of infinitely smooth maps (Ghys and Sergiescu). So corners in one picture of a group prove nothing about the group.

## What smoothness demands

Our examples come from [one criterion](../research/nonhyperlinear-by-copies-of-a-perfect-group.md). Think of a hotel. A group `A` works in the hotel, there is a copy of its work in each of infinitely many rooms, and one move does the same thing in all rooms at once. Suppose that all this happens inside a group of C^1 maps of `[0,1]`. A fixed point of a map is *neutral* if the derivative there is 1, and *hyperbolic* if not.

1. **The guests are neutral.** Every element of `A` has derivative 1 at each of its fixed points. *Why:* copies have the same derivatives at corresponding fixed points. If one guest had a fixed point with derivative 2, the move that works in all rooms would have infinitely many of them. They accumulate somewhere, and there the derivative is 1. ([Theorem A](../research/smooth-hotels-copy-only-neutral-elements.md))
2. **The building is not neutral.** Together with the map that carries the whole hotel into one of its rooms, the guests generate a group in which some element has a hyperbolic fixed point. *Why:* the hotel sits inside itself, and so on without end. In `n` steps this gives `2^n` disjoint intervals. If every map were neutral, the intervals would shrink more slowly than every exponential, and `2^n` of them would not fit into `[0,1]`. ([Theorem E](../research/towers-force-hyperbolic-fixed-points.md))
3. **It cannot be slow.** Whenever such a group acts on a totally ordered set, preserves the order, and its central element `c` moves a point, some orbit grows exponentially. *This closes a door:* Kim, Matte Bon, de la Salle and Triestino ([arXiv:2410.02614](https://arxiv.org/abs/2410.02614)) turn every action that preserves an order, and in which all orbits are slow, into a C^1 action. No group that satisfies our criterion can be made smooth in this way with `c` still moving a point. ([Theorem C](../research/smooth-hotels-copy-only-neutral-elements.md))
4. **None of our three ordered examples is smooth.** In every C^1 action on `[0,1]` of one of these groups the central element does nothing.
   - *The two groups built from Thompson's groups.* In one of them `A` is finitely generated and perfect (equal to its own commutator subgroup), and a finitely generated group of C^1 maps of `[0,1]` is never perfect, unless it is trivial (Thurston). In the other one `A` contains Thompson's group `F`. If `F` acts with neutral fixed points only, all its commutators act trivially, and this forces `c` to act trivially. ([Corollary 3](../research/towers-force-hyperbolic-fixed-points.md))
   - *The group with eight generators.* Its rooms lie in a row, and a guest can walk along the row. Each room has a switch, and the guests can put it into many positions. *Why this is too much:* guests are neutral, so they shrink intervals more slowly than every exponential, no matter how many different guests we use. With `M` positions in each of `n` rooms there are `M^n` disjoint intervals, none much shorter than `C^-n`, where `C` does not depend on `M`. For large `M` they do not fit into `[0,1]`. So in some room the guests hardly move the switch, and this contradicts the way the hotel is built. ([Theorem F](../research/row-hotels-with-commuting-switches-are-not-smooth.md))
5. **A little more smoothness is impossible.** If the derivatives satisfy a Hölder condition, with any exponent `a > 0`, then `c` does nothing. This holds for every group that satisfies the criterion. *Why:* two maps with a central commutator `c` are a switch. For C^2 maps already one switch forces `c = 1`; this is a classical theorem of Plante and Thurston. With `n` independent switches it happens for every exponent `a > 1/n`, and a hotel has any number of independent switches. ([Theorem G](../research/independent-switches-exclude-hoelder-derivatives.md))

For C^1 maps in general, items 1 to 3 are conditions, not a contradiction. We know no group of C^1 maps of `[0,1]` that satisfies the criterion with `c != 1`, and no proof that there is none.

## What is open

- **The main question.** Is there a group of C^1 diffeomorphisms of `[0,1]` that is not hyperlinear, or not sofic? In this repository and in one web search we found neither an answer nor a place that asks.
- **Hotels of another shape.** The proof for the group with eight generators uses that the rooms lie in a row, that a guest walks along the row, and that the switches commute. Can a group that satisfies the criterion without one of these have a C^1 action on `[0,1]` in which `c` moves a point? By item 5 the derivatives could not satisfy any Hölder condition.
- **A smaller question, needed for any example by this method.** Is there a finitely generated group `A != 1` of C^1 diffeomorphisms of `[0,1]`, all of whose fixed points are neutral, that contains in its commutator subgroup infinitely many commuting copies of itself, and for each of its generators one element that acts in all copies at once?
- **C^2 maps, by another method.** Item 5 is about our method. It does not say that groups of C^2 maps are hyperlinear. We do not know this even for infinitely smooth maps.

## How sure is this?

Theorems A to G and their corollaries were proved by hand by an AI agent and read by other AI agents; the reviews say who read what. No human expert has read them, and they are not in Lean. (What is proved in Lean is the first step of the ladder: there is a group with eight generators that is left-orderable and locally indicable, but not hyperlinear. This is `exists_eight_generators` in `GroupApproximation/TwoTapes/FirstGroup/Main.lean`. Nothing of items 1 to 5 is in Lean.) Parts are close to known results: to Hurder and Langevin in item 2 (exponential growth of derivatives gives a hyperbolic fixed point), and to Brum, Matte Bon, Rivas and Triestino ([arXiv:2104.14678](https://arxiv.org/abs/2104.14678)) for Thompson's group `F`; item 5 follows the method of Deroin, Kleptsyn and Navas, and Escayola and Rivas ([arXiv:2305.00342](https://arxiv.org/abs/2305.00342)) have the bound `1/n` for Heisenberg groups. We say "we found no earlier source" and not "new".
