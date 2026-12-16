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

**Known cases.**

* `n <= 3`: Fried and Goldman 1983. `n <= 6`: Abels, Margulis and Soifer, https://arxiv.org/abs/2011.12788, in print since December 2026 as *Affine groups acting properly discontinuously*, https://doi.org/10.1007/s00222-026-01465-x; a proof for `n <= 5` is also in Tomanov, https://arxiv.org/abs/1507.08179.
* Linear part in `O(n-1,1)`: Goldman and Kamishima 1984. Linear part in `O(n-2,2)`: Abels, Margulis and Soifer.
* All simple factors of the Zariski closure of real rank at most `1`: Soifer, Tomanov.
* Linear part Anosov: S. Choi, https://arxiv.org/abs/2009.11127, and Canary and Tsouvalas (J. Topology 13 (2020), 1497–1520).
* Added here: `Γ` has a virtually solvable normal subgroup of Hirsch length at least `n - 5`, for every `n`: [[auslander-conjecture-for-large-solvable-radical]].

**A weaker form, also open.** Can the fundamental group of a closed complete affine manifold of dimension at least `2` be word hyperbolic? Choi calls it a well-known conjecture that it cannot.

## Attempts

1. **Hirsch length `n - 6`.** *Tried:* the proof of [[crystallographic-quotients-of-dimension-at-most-five]] for a quotient `X_1` of dimension `6`. The same list leaves `SL_5` on `5+1`, `SO(3,2)` on `5+1`, `Sp_4` on `4+1+1`, `SL_4` on `4+1+1`, `SL_3 × SL_2` on `3+2+1` and `SL_3 × SO(2,1)` on `3+3`. The first is excluded like `4+1`, and the next two because the group would be a cocompact lattice. *Breaks at:* the last three, in general; for some positions of the summands the same arguments still work. For `SL_4` on `4+1+1`, if both trivial directions lie in the fibre, an element may act on the two-dimensional fibre over its fixed point by a polynomial map and not by a translation; then the heights of `g^{-m}x` and `h^mx` differ by a polynomial in `m`, and one choice of `x_m` does not make both bounded. For `SL_3 × SL_2` and `SL_3 × SO(2,1)` the summand `2` or the second summand `3` can lie in the fibre, and then the fibres are not lines with trivial action. *Would revive it:* the argument of Abels, Margulis and Soifer for `n = 6`, carried over from affine to polynomial maps. If the group acts on `X_1` by affine maps, their theorem already gives this case.
2. **Dimension 7.** *Breaks at:* linear part dense in `SO(4,3)` or in the split group `G_2` in dimension `7`. Abels, Margulis and Soifer state both as open problems. The sign of the displacement of an element equals that of its inverse, and the symmetric spaces have dimension `12` and `8`, so neither the dynamical nor the cohomological argument starts.
3. **Hyperbolic groups.** *Tried:* `Γ` preserves volume up to sign (Goldman and Hirsch), and the volume form of `R^n` gives a nonzero class in `H^n(Γ,R)`, the `n`-th cup power of the translation class in `H^1(Γ,R^n)`. It is the pullback of a class of the group of volume preserving affine maps that is not bounded, because the homotheties multiply it by `t^n` and act trivially on the bounded cohomology. *Breaks at:* the pullback to a hyperbolic group `Γ` may still be bounded, and for `n >= 2` it is. *Would revive it:* a proof that closed complete affine manifolds have simplicial volume zero, which would exclude hyperbolic groups. Bucher, Connell and Lafont, https://arxiv.org/abs/1610.00832, prove this when the holonomy is injective and contains a pure translation.
