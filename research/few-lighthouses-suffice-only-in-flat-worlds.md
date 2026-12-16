---
rg: 2
id: few-lighthouses-suffice-only-in-flat-worlds
kind: claim
title: "How many lighthouses, at distance at most a constant times n, does one need in an infinite group to know, up to a bounded error, where one is in the ball of radius n, if one sees only the distances to the lighthouses? For virtually Z^d groups exactly d, if the allowed error and the constant are large enough, for all large n; for all other finitely generated groups the number tends to infinity with n. For the Heisenberg group with its two usual generators it is of the order n; for hyperbolic groups that are not virtually cyclic it is of the order of the whole ball; for the lamplighter group it depends on the generators: n/log n for some, 2^n for others"
distinct_from:
  two-colours-tell-all-places-apart: there one sees the colours of all places nearby and nothing far away; here one sees only a few numbers, the distances to places that may be far away.
---

![Three worlds. In the flat city two far lighthouses fix the place. In the staircase world two ways of the same length end on different floors, so a far lighthouse cannot tell these floors apart. In the tree every twig needs its own lighthouse](artifacts/ga-tarski/lighthouses.svg)

You are somewhere in a large city, at most `n` streets away from its centre. You know the map, but not where you are. There are a few lighthouses, and for each of them you know how many streets away it is. *How many lighthouses are needed, so that you know where you are?*

Let `G` be a group with a finite symmetric generating set, `d` the word metric, `B(n)` the ball of radius `n` around 1 and `β(n) = |B(n)|`. Fix an error `C ≥ 0` and a number `A ≥ 1`. A set `L ⊂ B(An)` of places is *enough for `B(n)`* if any two places `x, y ∈ B(n)` with `d(x,l) = d(y,l)` for all `l ∈ L` satisfy `d(x,y) ≤ C`. Let

`λ(n) = λ_{C,A}(n)`

be the smallest number of elements of such a set, the **lighthouse number** of the ball. The lighthouses may be different for different `n`.

**Theorem 1 (only flat worlds).** Let `G` be a finitely generated group.

1. If `G` has a subgroup `Z^d` of finite index, there are `C_0` and `A_0` such that for all `C ≥ C_0` and `A ≥ A_0`: `λ(n) = d` for all large `n`.
2. If `G` has no abelian subgroup of finite index, then `λ(n) → ∞`, for all `C` and `A`.

So for large `C` and `A` a bounded number of lighthouses is enough exactly if the group is virtually abelian, and then the best number is the dimension. More precisely, in case 2: if `G` has a nilpotent subgroup of finite index, `λ(n) ≥ c log n` for large `n`, with a `c > 0` that does not depend on `C` and `A`; if not, `β(n)` grows faster than every power of `n`, and `λ(n) ≥ log(β(n)/β(C)) / log(2n+1)`.

**Theorem 2 (the staircase world).** Let `H = ⟨a, b | [a,b] commutes with a and b⟩` be the Heisenberg group with the generators `a, b` and their inverses, and let `A ≥ 20`. There are `c, c' > 0` such that for every `C ≥ 0` and all large `n`

`c n/(C+1)² ≤ λ(n) ≤ c' n/(C+1)²`.

With `11n+2` lighthouses in `B(20n)` one knows the place exactly (`n ≥ 11`). The lower bound is true wherever the lighthouses stand.

**Theorem 3 (hyperbolic worlds).** Let `G` be a hyperbolic group that is not virtually cyclic, with any finite generating set. For every `C` there is a `c > 0` such that `λ(n) ≥ cβ(n)` for all large `n`, wherever the lighthouses stand. So there is nothing better, up to a constant factor, than a lighthouse at every place. In the free group with two generators `λ(n) ≥ 4·3^{n-M-1}` for `n > M = ⌊C/2⌋ + 1`.

**Theorem 4 (the same group with other streets).** Let `G = Z/2 ≀ Z` be the lamplighter group, `t` a step to the right, `a` the switch of the lamp at the present place.

1. For the generators `t, a` (and inverses) and `A ≥ 11` the number `λ(n)` is of the exact order `n/log n`, for every `C`.
2. For the generators `t, ta` (and inverses) `λ(n) ≥ 2^{n-M}` for `n > M = ⌊C/2⌋ + 1`, wherever the lighthouses stand, and `β(n) ≤ 2^{n+4}`.

So in general the order of growth of `λ(n)` is *not* a property of the group. What does not depend on the streets is whether `λ(n)` stays bounded for large `C` and `A`, and the bound itself, the dimension `d`.

| world | places in `B(n)` | lighthouses (for large `C` and `A`) |
|---|---|---|
| virtually `Z^d` | about `n^d` | `d` |
| Heisenberg group, generators `a, b` | about `n^4` | about `n` |
| lamplighter group, generators `t, a` | exponentially many | about `n/log n` |
| lamplighter group, generators `t, ta` | about `2^n` | about `2^n` |
| hyperbolic, not virtually cyclic | about `e^{hn}` | about `e^{hn}` |

**Why it is so.** *Flat.* From far away the circles around a lighthouse look like straight lines. In `Z^d` one lighthouse measures one coordinate, and `d` of them measure all. Counting shows that fewer are not enough: `m` lighthouses give at most `(2n+1)^m` different answers.

*Staircase.* The Heisenberg group is like a city with infinitely many floors. If one walks around a block, one does not come back to the same place, but to a place above or below it, as many floors away as the block has area. If the lighthouse is far away, the way to it can be bent a little, without becoming longer, so that it encloses more or less area. So very many floors above a place are at the same distance from the lighthouse, up to a few steps, although they are far from each other. Every nilpotent group that is not virtually abelian has such floors. The only danger is that the way to the lighthouse stays near a street along which bending does not help. In the proof we show that this happens only for a small part of all places.

*Tree.* Behind every twig there are places that differ only in what comes after it. The lighthouses that are not on this twig see no difference. Hyperbolic groups look like trees from far away.

*Lamps.* With the generators `t, a` a lighthouse can count: from a well chosen place the distance tells how many lamps of a given set are on. To find out by such counts which of `n` lamps are on is the old puzzle of the coins and the scales, and about `2n/log_2 n` counts are enough. With the generators `t, ta` switching a lamp costs nothing when one passes it. So a lighthouse that must send a walker past a lamp anyway does not notice it.

**For students.** The question, three worlds with short full proofs, a picture and exercises are on [a page of their own](../notes/new-branches/lighthouses.md).

**A second page on the same question.** `number-of-towers-that-locate-a-point-in-a-ball`, written shortly after this one, counts in another way: up to `M` places may remain possible, in place of a bounded error `C`, and the towers may stand anywhere. For the Heisenberg group with its two usual generators it finds between `c n/M` and `24 n/M + 4` towers for `1 ≤ M ≤ n` and large `n`.

**What this is good for.** To give addresses in a network by the distances to a few fixed nodes is an old and practical idea (landmarks, beacons, anchors, metric dimension). Theorem 1 says for which infinite networks with the symmetry of a group it can work with a fixed number of nodes. Two known theorems show that it matters that the numbers are distances, and that they are exact.

- *Other short addresses exist in every world of polynomial growth.* Krauthgamer and Lee (Combinatorica 27 (2007), 551–585) showed that such a network can be drawn in a grid `Z^m` with diagonals, such that different places go to different points and neighbours to neighbours. So `m` numbers are enough for an address, and each changes by at most 1 along a street. In the Heisenberg group these numbers cannot be distances to lighthouses.
- *Approximate distances are cheap.* Kleinberg, Slivkins and Wexler (FOCS 2004; J. ACM 2009) showed for all doubling metrics, and so for all worlds of polynomial growth, that a number of beacons which does not depend on `n` is enough to know all but a share `ε` of the distances up to a factor `1 + δ`. In the Heisenberg group this tells the floor only roughly.

**What this does not say.** The error `C` is fixed while `n` grows. In part 1 of Theorem 1 the constants `C_0` and `A_0` depend on the generators, and `C ≥ C_0` is needed: in `Z × Z/2` with the generators `(±1,0), (±1,1)` the places `(k,0)` and `(k,1)` are told apart only by a lighthouse at one of them, so for `C = 0` one needs at least `2n+1` lighthouses if `n ≥ 2`. For general nilpotent groups `c log n` is only a lower bound; we do not believe that it is the truth.

**Open.**

1. *Nilpotent groups.* Is `λ(n)` at least a power of `n` for every nilpotent group that is not virtually abelian? Which power belongs to which group, and does it depend on the generators? (Section 7 of the proof has a condition under which `λ(n) ≥ cn^{s-1}` for class `s`. It holds for the Heisenberg groups of all dimensions with the usual generators, also times `Z^k`; there `λ(n) ≥ cn`.)
2. *Very far lighthouses.* Is part 2 of Theorem 1 true for all nilpotent groups if the lighthouses may stand anywhere? For groups that are not virtually nilpotent it is. It is also true, with any finite generating set, if a torsion-free nilpotent subgroup `N` of finite index, of class `s`, has a last term `γ_s(N)` of rank 1, for example for the Heisenberg groups of all dimensions, also times `Z^k` (section 6 of the proof). A first case that we cannot do in general is the free nilpotent group of class 2 with three generators.
3. *Good and bad streets.* Does every group of exponential growth have a finite generating set for which `λ(n) ≥ cβ(n)`? Which groups have one for which `λ(n)` is as small as the counting bound allows, of the order `n/log n`? The lamplighter group has both. Hyperbolic groups have only the first kind.

**Earlier work.** The *metric dimension* of a graph is the smallest number of lighthouses with which every place is found exactly (Slater; Harary and Melter). For single infinite graphs it was studied by Cáceres, Hernando, Mora, Pelayo and Puertas (arXiv:0904.4826), by Biró, Novick and Olejnikova (arXiv:2205.06889) and by Biró, Boone, Novick and Torek (arXiv:2604.14405). For the Cayley graphs of `Z^d`, `d ≥ 2`, it is infinite for every finite generating set (Lei, Wang and Dai, Mathematics 13 (2025), 462). In fact, if the same finite set of lighthouses shall serve for all `n`, the answer is easy, even with an error `C`: this is possible only in virtually cyclic groups, the finite ones included (section 1 of the proof). This is why we ask for each ball separately. The counts with `2n/log_2 n` sets are due to Lindström and to Cantor and Mills. A related question is how a group looks from infinitely far away: an infinite group has only finitely many horofunctions exactly if it is virtually cyclic (Bodart, Ron-George and Yadin, arXiv:2511.20495, with earlier work), and it is a conjecture that it has only countably many exactly if it is virtually abelian (printed as Conjecture 1 in Bodart and Tashiro, arXiv:2407.11943). We found no earlier answer to the question on this page. The proof uses Gromov's theorem on groups of polynomial growth.

Theorem 3 for all hyperbolic groups, Theorem 4, and the exact dependence on `C` in Theorem 2 were found by the first referee of this page, an AI agent. In the first version they were open questions. The second referee, another AI agent, found the partial answers in open questions 1 and 2 and the remark on a fixed set of lighthouses.

Proof: `few-lighthouses-suffice-only-in-flat-worlds-proof`.
