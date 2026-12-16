---
rg: 2
id: bridges-on-infinite-networks-work-as-traps
kind: claim
title: On an infinite network each end of a bridge can work like a trap, so on a line with a bridge at every m-th place the best angle is pi/m, twice the best angle for finite rings
distinct_from:
  few-bridges-on-a-ring-best-in-groups-of-three-or-two: that is about finite rings, where the best angle is pi/(2m); this is about infinite networks, where it is pi/m, for a reason that has no finite counterpart.
  adding-bridges-makes-every-infinite-graph-fast: that shows that evenly spread bridges can make a network fast at all; this shows how fast, up to a constant, and exactly in the limit for the line.
artifacts:
  - research/artifacts/bridges/each-end-a-trap.svg
---

**In plain words.** Bridges cost money, so let only every `m`-th place on an endless line have one. How quickly can a walker get lost? On long finite rings ga-reduced found the answer (`few-bridges-on-a-ring-best-in-groups-of-three-or-two`): evenly spaced ends are poor, groups of three are better, and nothing is better than pairs with a few threes. On an *infinite* line one can do much better than on any finite ring, and with evenly spaced ends. One only adds a few *switching stations*, so rare that one can hardly find them. The best possible bridges then work like traps: a walker who reaches an end of a bridge is lost, almost as if they were taken away. On a finite ring one has to pay two ends for one trap. On an infinite line each end is a trap.

**Definitions.** Let `G` be an infinite connected graph with all degrees at most `D`. For a finitely supported function `f` on the vertices let `E_G(f)` be the sum of `|f(v) − f(w)|²` over all edges. A set `B` of *bridges* is a set of additional edges such that no two of them have a common end. The *gap* of `G + B` is

`λ(G + B) = inf E_{G+B}(f) / ‖f‖²`,

over all finitely supported `f ≠ 0`. It measures how fast a walker gets lost: let the walker cross each edge and each bridge at their place with the chance `1/N`, where `N ≥ 2D + 2`, and stay otherwise; then the norm of this walk is `1 − λ(G + B)/N`.

For a set `E` of vertices let `λ₀(E)` be the infimum of `E_G(f)/‖f‖²` over all finitely supported `f ≠ 0` that vanish on `E` (and `∞` if there is none). This is the gap for a walker on `G` without bridges who is taken away as soon as they reach a place of `E`. We say that there are *traps* at `E`.

On the line `ℤ` we write `λ(ℤ + B) = 2 − 2 cos h` with `0 ≤ h ≤ π` and call `h` the *angle*, as for finite rings. If the walker takes each edge and the bridge with chance `1/4` and stays otherwise, the norm of the walk is `(1 + cos h)/2`. So for small `h` a factor `1/e` takes about `4/h²` steps. A bare ring of `N` places has the angle `2π/N`.

A *station* is a path of four vertices in `G`.

## Statement

**1. (Bridges are at most as good as traps, and they can be nearly as good.)** If all ends of the bridges `B` lie in a set `E′`, then `λ(G + B) ≤ λ₀(E′)`. Conversely let `E` be any infinite set of vertices, and let infinitely many stations be given that are disjoint from each other and from `E`; they may be as rare as one likes. Then there is a set `B` of bridges, whose ends are exactly the places of `E` and of the stations, with one bridge at each, such that

`λ(G + B) ≥ λ₀(E) / (125 D)`.

**2. (The line, bound.)** If some `m − 1` consecutive places of `ℤ` have no bridge, `m ≥ 2`, then the angle of `ℤ + B` is at most `π/m`. This is so whenever the ends of the bridges have lower density at most `1/m`.

**3. (The line, nearly reached.)** Let `m ≥ 5`, let `E = mℤ`, and let infinitely many disjoint stations be given between the multiples of `m`, as rare as one likes. Then the bridges `B` constructed in the proof of part 1 satisfy

`λ(ℤ + B) ≥ (2 − 2 cos(π/m)) / (1 + 29/√m)²`.

So for the angle `h` of `ℤ + B` we have `liminf m h ≥ π` for `m → ∞`, for all choices of stations.

**4. (Without stations.)** If the ends of the bridges are exactly the multiples of `m`, with one bridge at each, `m ≥ 1`, then the angle is at most `π/(6m)`.

![Four ways to use bridges with one end in m places. As slow as a bare ring of 12 m, 6 m and 4 m places for the three finite designs, and of 2 m places for the infinite line with rare stations](artifacts/bridges/each-end-a-trap.svg)

## What this says

For large `m`, with one end in `m` places on average (stations of density zero are not counted):

| where the ends are | `m` times the angle | as slow as a bare ring of |
|---|---|---|
| evenly spaced, with the best partners (at most this) | `π/6` | `12 m` places |
| groups of three (ga-reduced) | `π/3` | `6 m` places |
| best possible on finite rings (Perez and Shen; ga-reduced) | `π/2` | `4 m` places |
| best possible on an infinite line | `π` | `2 m` places |

That random partners reach `π/6` for evenly spaced ends on long finite rings is on ga-reduced's page. That some partners reach it on the infinite line is expected, but not proved here. With bad partners the angle can be 0.

- **A set of density zero makes the difference.** By parts 3 and 4 the stations raise the angle of the line with ends at `mℤ` from at most `π/(6m)` to nearly `π/m`. For large `m` this is a factor of at least about six in the angle and of about 36 in time, and the stations can be so rare that they have density zero.
- **Hilbert's hotel.** Each station has three bridges to other stations and one bridge to a place of `mℤ`. The stations together form an infinite tree, and there the walker gets lost. On a finite ring there would have to be as many stations as places of `mℤ`, and most ends would lie in stations. On an infinite line one can give each place of `mℤ` its own station although the stations are rare: both sets are infinite, and the bridges may be long.
- **A single infinite network is not the limit of finite ones.** The bound for finite rings does not hold on an infinite line. So one should not read off from an infinite network how good a large finite one can be.
- **Where should bridges end?** By part 1 this is, up to a factor that depends only on the degree, the question where traps should be to catch a walker as soon as possible, as long as there is room for infinitely many stations.

**Idea.** Let `f` be a function with little energy. The network of stations, with a place of `E` at each, is a tree that branches everywhere, so `f` must be small there. So `f` is small at all places of `E`, as if there were traps.

**Idea of part 4.** The two ends of a bridge act together like one place with four long arms. The best network of such places is the 4-regular tree, and there `cos(m h) = √3/2`.

## What was known

The table for finite rings is from ga-reduced's page `few-bridges-on-a-ring-best-in-groups-of-three-or-two` and the note `notes/how-few-bridges.md`. The upper bound for finite rings is due to J. Perez and J. Shen, [arXiv 2612.13631](https://arxiv.org/abs/2612.13631). That infinite graphs without a mass transport principle can behave differently from limits of finite graphs is a well-known theme; for example M. Abért, Y. Glasner and B. Virág, "The measurable Kesten theorem", [arXiv 1111.2080](https://arxiv.org/abs/1111.2080), show that a unimodular random `d`-regular graph with the spectral radius of the tree is the tree, which is not so for single infinite graphs. We found no earlier statement of parts 1 and 3 (this graph and two web searches, 2026-12-16; short searches, and the papers were seen only in search results or are cited from other pages).

This answers a part of question 1 on `adding-bridges-makes-every-infinite-graph-fast`.

## Questions

1. For which groups besides the line do groups of three neighboring ends beat evenly spaced ends, if at most one place in `m` has a bridge, `m` is large, and no stations of density zero are used? We expect: only for groups that look like a line, that is, with a subgroup `ℤ` of finite index. The reason would be that on a line each group of ends lies in the walker's way, while in the plane a walker finds three neighboring ends hardly more often than one. This is not proved.
2. What is the exact value of the largest gap for given `m`? In part 3 the term `29/√m` is surely not best possible.
