---
rg: 2
id: auslander-conjecture-affine-crystallographic-groups
kind: claim
root: true
title: Every group that acts properly and cocompactly on R^n by affine maps is virtually solvable
---
**Statement** (L. Auslander, *The structure of complete locally affine manifolds*, Topology 3 (1964), suppl. 1, 131–139; stated there as a theorem, with a proof that has a gap). Let `Γ` be a group of affine maps of `R^n` that acts properly discontinuously and with compact quotient. Then `Γ` has a solvable subgroup of finite index.

In words: take a tile, that is, a bounded piece of `n`-dimensional space, and suppose that its images under a group of affine maps fill space, with only finitely many of them near every point. If the maps are rigid motions, the group is a crystal group and nearly commutative (Bieberbach). If the maps may stretch and shear, the conjecture says that the group is still nearly solvable; in particular it contains no nonabelian free group. Without the bounded tile this is false: Margulis found free groups that act properly by affine maps on `R^3`.

**Status: open** (searches on 2026-12-16: this graph, arXiv, web, Zenodo).

**Known cases.** Here `h` is the largest Hirsch length of a virtually solvable normal subgroup of `Γ`, and `S` is a Levi subgroup of the Zariski closure of `Γ`.

| Case | Who | What is in print | Where |
|---|---|---|---|
| `n <= 3` | Fried, Goldman | statement and proof | Adv. Math. 47 (1983), 1–49 |
| `n = 4, 5` | Tomanov; Abels, Margulis, Soifer | statement and proof | https://arxiv.org/abs/1507.08179, Theorem 4.5; https://arxiv.org/abs/2011.12788 |
| `n = 6` | Abels, Margulis, Soifer | statement and proof | https://arxiv.org/abs/2011.12788; *Affine groups acting properly discontinuously*, Invent. math., December 2026, https://doi.org/10.1007/s00222-026-01465-x |
| linear part in `O(n-1,1)` | Goldman, Kamishima | statement and proof | J. Differential Geom. 19 (1984), 233–240 |
| linear part in `O(n-2,2)` | Abels, Margulis, Soifer | statement and proof | Geom. Dedicata 153 (2011), 1–46 |
| simple factors of `S` of real rank at most `1` | Soifer; Tomanov | statement and proof | quoted in https://arxiv.org/abs/2011.12788 |
| Anosov linear part | Choi; Canary, Tsouvalas | statement and proof | https://arxiv.org/abs/2009.11127; J. Topology 13 (2020), 1497–1520 |
| every `n`, `h >= n - 3` | follows from Dekimpe, Petrosyan | the two results that give it | https://arxiv.org/abs/1007.2749 |
| every `n`, `h = n - 4` or `n - 5` | would follow from an announcement of Tomanov and from a credit to Tomanov in a survey | no proof found | details and proof in [[auslander-conjecture-for-large-solvable-radical]] |
| every `n`, `h = n - 6` | added here | nothing found for `n >= 7` | proof in [[auslander-conjecture-solvable-part-misses-six]] |

**A weaker form, also open.** Can the fundamental group of a closed complete affine manifold of dimension at least `2` be word hyperbolic? Choi calls it a well-known conjecture that it cannot.

## Attempts

1. **Hirsch length `n - 7`.** *Tried:* the proof of [[crystallographic-quotients-of-dimension-six]] for a quotient of dimension `7`. We did not work out the full list. *Breaks at least at three groups.* For `SO(4,3)` on `R^7` and the split group `G_2` on `R^7` the sign of a hyperbolic element equals that of its inverse, the symmetric spaces have dimension `12` and `8`, and there is no compact factor direction to turn in as for `SL_3 × SO(2,1)`. Abels, Margulis and Soifer state both as open problems for affine actions. For `SO(3,3)`, acting on `6+1`, the expanding space of an element is a maximal isotropic subspace of dimension `3`; two such subspaces of the same family always meet, so an element and a conjugate of its inverse are never transversal. *Would revive it:* for `SO(4,3)` a new source of opposite signs. In [[proper-actions-have-discrete-lorentz-part]] it is an element with a bounded part in one factor; a simple group has no such factor.
2. **Hyperbolic groups.** *Tried:* the volume form of `R^n` gives a nonzero class in `H^n(Γ,R)`, up to sign, the `n`-th cup power of the translation class in `H^1(Γ,R^n)` (Goldman and Hirsch). It is the pullback of a class of the group of volume preserving affine maps that is not bounded, because the homotheties multiply it by `t^n` and act trivially on the bounded cohomology. *Breaks at:* the pullback to a hyperbolic group `Γ` may still be bounded, and for `n >= 2` it is. *Would revive it:* a proof that closed complete affine manifolds have simplicial volume zero, which would exclude hyperbolic groups. Bucher, Connell and Lafont, https://arxiv.org/abs/1610.00832, prove this when the holonomy is injective and contains a pure translation, and Casali and Moraschini, https://arxiv.org/abs/2502.06303, when the group has an infinite amenable normal subgroup. Neither helps for hyperbolic groups with `n >= 2`. The Euler characteristic of a closed complete affine manifold is zero (Kostant and Sullivan 1975), which excludes hyperbolic groups with nonzero Euler characteristic.
