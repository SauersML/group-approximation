---
rg: 2
id: near-critical-random-quotients-have-no-shadow-proof
kind: route
title: Growth tightness makes the birthday bound for the quotient G/N smaller than the critical density of G
target: near-critical-random-quotients-have-no-shadow
requires:
  - birthday-bound-for-normal-generation
  - torsion-free-non-residually-finite-hyperbolic-group
  - torsion-free-nonsofic-hyperbolic-group
---

The last two prerequisites are used only for Corollary 2.

**Published theorems used.**
- (O) Ollivier, https://arxiv.org/abs/math/0301187, theorem on random quotients by elements of a sphere, with width `L = 1`: for a non-elementary hyperbolic group with harmless torsion, in particular for a
  torsion-free one, the random quotient at density `d` is, with probability tending to `1`, non-elementary hyperbolic if `d < 1/2` and trivial if `d > 1/2`.
- (AL) Arzhantseva and Lysenok, Math. Z. 241 (2002) 597--611: if `G` is non-elementary hyperbolic, `A` any finite generating set and `N` an infinite normal subgroup, then `h(G/N) < h(G)`.
- (C) Coornaert, Pacific J. Math. 159 (1993) 241--270: for a non-elementary hyperbolic group, `h(G) > 0` and `c e^(h(G) l) <= |B_l| <= C e^(h(G) l)` with constants `c, C > 0`.

**Theorem.** Since `G` is torsion-free, `N` is infinite, so `d_N < 1/2` by (AL).

Take `U = S_l`, the sphere of radius `l`, and `V = V_l`. Then `UA ⊆ V`. *The ratio `|U|/|V|` is bounded below.* Every element of length `l+j` is an element of length `l` times at most `j` generators. So
`|B_(l+w)| - |B_(l-1)| <= (1 + |A| + ... + |A|^w) |S_l|`. By (C) the left side is at least `c e^(h(G)(l+w)) - C e^(h(G)(l-1))`, and for a fixed large `w` this is at least a constant times `e^(h(G) l)`. Also
`|V| <= C e^(h(G)(l+1))`.

The image of `S_l` in `G/N` lies in the ball of radius `l`, which has at most `e^(h(G/N) l + o(l))` elements. By part 1 of `birthday-bound-for-normal-generation`,

```text
β  >=  c' e^( - h(G/N) l - o(l) ) .
```

With `K = |R|`, which is at least a constant times `e^(d h(G) l)`, we get `K β^(1/2) >= c'' e^((d h(G) - h(G/N)/2) l - o(l))`. This tends to infinity when `d > d_N`. So with probability tending to `1`, exponentially fast,
`N⟨⟨R⟩⟩ = G`, which says that `N` maps onto `Q`. For `d < 1/2`, (O) gives the rest.

**Corollary 1.** Let `f : Q → H` be a homomorphism with `H` in `P`. The composite `G → Q → H` kills `N`, by the definition of `N`. Since `N` maps onto `Q`, `f` is trivial.

**Corollary 2.** Take for `P` the class of finite groups. Then `N` is the intersection of the subgroups of finite index, and `N ≠ 1` means that `G` is not residually finite. For the class of sofic groups, suppose `N = 1`.
Then `G` embeds in a product of sofic groups. Each finite set of elements of `G` is then separated by a map to a finite product of sofic groups, which is sofic, so `G` is sofic. So `N ≠ 1` when `G`
is not sofic. Both groups are torsion-free and not virtually cyclic, because virtually cyclic groups are residually finite.

**Corollary 3.** For `g ∈ F` let `N_g` be the normal closure of `g` in `G`. Apply the theorem to the finitely many `N_g` and take for `d_F` the largest `d_(N_g)`. Then the image of each `g ∈ F` normally
generates `Q`. For the second sentence, take for `F` the set of nontrivial elements of length at most `2r`. If a quotient of `Q` identifies two different elements `x, y` of the ball of radius `r`, then it kills the image of
`x^-1 y ∈ F`, so it kills `Q`.

**The converse direction.** Let `P` be closed under subgroups, finite products and limits of marked groups, and let `G` be torsion-free, non-elementary, hyperbolic and not in `P`. As for sofic groups, `G` is not residually `P`: if it
were, it would be a limit of its images in finite products of groups in `P`. So Corollary 1 applies, and random quotients at densities close to `1/2` have no nontrivial map to a group in `P`, with overwhelming probability.
Torsion-free elementary hyperbolic groups are trivial or infinite cyclic. They are in `P` too: by what was just shown, the premise puts the free group `F_2` in `P`, hence its cyclic subgroups.
