---
rg: 2
id: near-critical-random-quotients-have-no-shadow
kind: claim
title: "All or nothing: a torsion-free hyperbolic group is residually P, or its random quotients near the critical density have no nontrivial map to any group in P"
distinct_from:
  hyperbolic-soficity-reduces-to-sofically-trivial-quotients: "that produces one quotient, by small cancellation, and concerns soficity; this is about random quotients, for every class of groups, with an explicit range of densities"
---

**Setting.** Let `G` be a torsion-free non-elementary hyperbolic group and `A = A^-1` a finite generating set. Write `h(G)` for the exponential growth rate of `G`, and
`h(G/N)` for that of a quotient with the image of `A`. Let `V_l` be the set of elements of `G` of length `l-1`, `l` or `l+1`. The *random quotient of `G` at density
`d`* is `Q = G/⟨⟨R⟩⟩`, with `R` a uniformly random set of `|V_l|^d` elements of `V_l` (rounded down). "With overwhelming probability" means with probability tending to `1` as `l → ∞`.
Ollivier proved that `Q` is non-elementary hyperbolic for `d < 1/2` and trivial for `d > 1/2`.

**Theorem.** Let `N ≠ 1` be a normal subgroup of `G`, and put `d_N = h(G/N) / (2 h(G))`. Then `d_N < 1/2`, and for `d_N < d < 1/2`, with overwhelming probability, `Q` is
non-elementary hyperbolic and `N` maps onto `Q`.

**Corollary 1 (all or nothing).** Let `P` be any class of groups, and let `N` be the intersection of the kernels of all homomorphisms from `G` to groups in `P`. If `N ≠ 1`, that is, if `G`
is not residually `P`, then for `d_N < d < 1/2`, with overwhelming probability, `Q` is an infinite hyperbolic group and every homomorphism from `Q` to a group in `P` is trivial.

**Corollary 2 (two cases that occur).**
- *Finite groups.* OpenAI's torsion-free hyperbolic group that is not residually finite (`torsion-free-nonrf-hyperbolic-via-openai`) has, at all densities in an interval below `1/2`, random
  quotients that are infinite and have no nontrivial finite quotient.
- *Sofic groups.* The same holds with "sofic" in place of "finite" for the group of Sandhu and Thom (`torsion-free-nonsofic-hyperbolic-group`).

**Corollary 3 (near the critical density, random quotients look simple).** For every finite set `F ⊂ G \ {1}` there is `d_F < 1/2` such that for `d_F < d < 1/2`, with overwhelming
probability, each element of `F` normally generates `Q`. So for every `r` there is `d_r < 1/2` such that, for `d_r < d < 1/2` and with overwhelming probability, every nontrivial quotient of `Q` is
injective on the ball of radius `r` of `G`. This applies to free groups `G`, that is, to random groups with relators of the lengths `l-1`, `l` and `l+1`. (With one even length it is false, because `Q` then maps onto `Z/2`.)

**What it explains.** Olshanskii, and Kapovich and Wise, showed that if some hyperbolic group is not residually finite, then some nontrivial hyperbolic group has no nontrivial finite quotient. Corollary 1 says that
for a torsion-free group that is not residually `P`, almost every random quotient near the critical density has no nontrivial map to a group in `P`. The range of densities depends on `P`. In the other direction: *if for each torsion-free non-elementary hyperbolic group some random quotient
at densities arbitrarily close to `1/2` keeps, with probability not tending to `0`, a nontrivial map to a hyperlinear group, then every torsion-free hyperbolic group is hyperlinear.* The
same holds for MF groups and for any class closed under subgroups, products and limits.

**A sharper range.** By part 2 of `birthday-bound-for-normal-generation`, `N` also maps onto `Q` when `|R|` is much larger than `|V_l| / |N ∩ S_2l|^(1/2)`. If the growth rate `h(N)` of `N` in `G` is a
limit along even radii, this is the range `d > 1 - h(N)/h(G)`. It has the same form as Ollivier's critical density `1 - η` for quotients by random words, with `η` the cogrowth. By a theorem of Coulon, Dal'Bo and
Sambusetti (https://arxiv.org/abs/1709.07287), `h(N) = h(G)` exactly when `G/N` is amenable.

**Sources.** Y. Ollivier, *Sharp phase transition theorems for hyperbolicity of random groups*, GAFA 14 (2004), https://arxiv.org/abs/math/0301187, Theorem 3 (elements of a sphere). G. N. Arzhantseva
and I. G. Lysenok, *Growth tightness for word hyperbolic groups*, Math. Z. 241 (2002) 597--611. Neither the theorem nor the corollaries were found in the literature (searched 2026-12-16); the proof is short.
