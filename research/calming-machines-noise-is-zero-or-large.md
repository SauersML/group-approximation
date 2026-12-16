---
rg: 2
id: calming-machines-noise-is-zero-or-large
kind: claim
title: In a group with a calming machine the noise of its moves obeys a zero-one law, in every unitary representation it is either at least a fixed amount on every vector or arbitrarily small on some, and the same holds for fences in actions on sets
distinct_from:
  calming-machines-reverse-in-finite-dimension: that concerns finite dimension, where a slow vector is near an almost fixed one; this holds in every unitary representation, also of infinite dimension, and says only that slower vectors exist.
  a-t-menable-groups-have-no-one-way-machine: that uses the same iteration to bound the motion under the conjugates of S; this follows the length of the vectors.
---

Calming machines `(S, g)` with their data `Λ, θ, K` are defined in `calming-machines-reverse-in-finite-dimension`; `E_S(v)^2 = Σ_(s∈S) |sv - v|^2`. We may take `K > 0`, and `θ ≥ 0`, because `E_S ≥ 0` (replace `θ` by `max(θ, 0)`). Let `S` be nonempty.

**Theorem.** Let `(S, g)` be a calming machine in a group `G`, and put `α = (1 - θ)/(2K)`.

1. *Noise.* In every unitary representation of `G` one of two things holds: either `E_S(v) > α|v|` for every vector `v ≠ 0`, or for every `ε > 0` there is a vector `v ≠ 0` with `E_S(v) ≤ ε|v|`.
2. *Fences.* Let `h = α^2/(2|S|)`, and let `G` act on a set `X` by permutations. For a finite nonempty `F ⊆ X` let `φ(F) = max_(s∈S) |sF \ F| / |F|`. Then either `φ(F) > h` for all finite nonempty `F ⊆ X`, or for every `ε > 0` there is a finite nonempty `F` with `φ(F) ≤ ε`.

The numbers `α` and `h` depend on the machine only, not on the representation or on `X`.

**Examples.** By `cheap-copies-give-a-calming-machine`, Brin's group `2V` and the group of lamps and rooms have calming machines, with `S` a finite set of moves of order 2 inside one half. (In `2V` it generates all elements supported in that half. In the other group it generates the group `A` of moves of one half that is used there.) So for these groups the moves in `S` obey the law in every unitary representation and in every action of the whole group on a set.

**The law is not automatic.**

- *Noise.* Let the group of integers act on the complex numbers, its generator by multiplication by `e^(ia)` with a real number `a` that is not a multiple of `2π`, and let `S` consist of this generator. Then `E_S(v) = |e^(ia) - 1| |v|` for all `v`, which is positive for `v ≠ 0` and as small as we like. So no `α` works for all `a`.
- *Fences.* Take the tree in which three branches meet at every branching point, and divide each branch into `L ≥ 2` edges. Colour the edges with three colours such that edges that meet have different colours. Let `a, b, c` be the permutations of the points that exchange the two ends of every edge of colour 1, 2, 3 and fix all other points. So the free product of three groups of order 2 acts, with `S = {a, b, c}`. The set `F` of the `L - 1` points inside one branch has `φ(F) ≤ 2/(L - 1)`. But for fixed `L` the numbers `φ(F)` have a positive lower bound, because the tree has one. So no `h` works for all `L`.

**Meaning.** In a unitary representation of a group `G` with a calming machine `(S, g)`, take the greatest lower bound of the noise `E_S(v)` over all unit vectors `v`. It is a number that cannot be small and positive: it is `0` or at least `α`. In the same way, if some action of `G` on a set has one finite set with a fence of at most the share `h`, then it has finite sets with fences of at most any given positive share.
