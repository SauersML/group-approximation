---
rg: 2
id: shadow-of-random-quotients-phase-change-proof
kind: route
title: At small density the relators stay long and generic in the free factor, so small cancellation applies there
target: shadow-of-random-quotients-phase-change
requires:
  - near-critical-random-quotients-have-no-shadow
  - torsion-free-nonsofic-hyperbolic-group
---

The second prerequisite is used only to say that the theorem is not empty for sofic groups. Write `π : G → F_m` for the map that kills `H`, `M` for its kernel, and `X` for the chosen basis with its inverses. Lengths in
`G` refer to the given generating set and lengths in `F_m` to `X`. The group `G` is torsion-free and hyperbolic, and non-elementary.

**Part 2.** Let `N` be the intersection of the kernels of all maps from `G` to groups in `P`. If `N = 1`, then `G` is a limit of its images in finite products of groups in `P`, so `G` is in `P`, and so is its subgroup `H`, a contradiction. So
`N ≠ 1`, and Corollary 1 of the prerequisite gives part 2 with any `d_2 >= h(G/N)/(2h(G))`, `d_2 < 1/2`.

**Part 3.** Ollivier, https://arxiv.org/abs/math/0301187, Proposition `mainprop2` in the arXiv source: with overwhelming probability there is `α_1 > 0`, depending only on `G` and `d`, such that every strongly reduced diagram with at least one new relator has
boundary length at least `α_1 l`, and every word that is trivial in `Q` bounds a strongly reduced diagram. So a word of length less than `α_1 l` that is trivial in `Q` is already trivial in `G`. Hence the marked groups `Q` agree with `G` on balls
whose radius grows with `l`. Since `P` is closed under limits and `G` is not in `P`, there is a radius `r` such that no marked group that agrees with `G` on the ball of radius `r` is in `P`. So `Q` is not in `P`.

**Part 1.** *Step 1: images are long.* Let `h(M)` be the growth rate of `M` in `G`, as an upper limit. Since `G/M = F_m` is not amenable, `h(M) < h(G)` by Coulon, Dal'Bo and Sambusetti, https://arxiv.org/abs/1709.07287, first theorem of
the introduction. Let `ε > 0`. If `g ∈ V_l` and `s = π(g)` has length at most `εl`, regard `s` as an element of `F_m ⊂ G`. Then `g s^-1 ∈ M` has length at most `(1+ε)l + 1`. So the number of such `g` is at most

```text
|B_(εl)(F_m)| · |M ∩ B_((1+ε)l+1)|  <=  exp( (ε log(2m) + (1+ε)(h(M)+ε)) l + O(1) )      for large l.
```

For small `ε` this is at most `e^((h(G) - 2c) l)` with some `c > 0`. Fix such `ε` and `c`. Since `|V_l|` is at least a constant times `e^(h(G) l)`, a random element of `V_l` has image of length at most `εl` with probability `O(e^(-2cl))`. If
`d h(G) < c`, then with overwhelming probability all relators have images of length more than `εl`.

*Step 2: images are uniform on spheres.* Every element of `G` has a unique normal form `q_0 t_1 q_1 t_2 ... t_k q_k` with `q_i ∈ H`, `t_i ∈ X`, and `t_(i+1) ≠ t_i^-1` whenever `q_i = 1` for `0 < i < k`. Its length is `k + Σ|q_i|`, and its image
is the end point of the path `t_1, ..., t_k` in the `2m`-regular tree, started at the root. An automorphism of the tree that fixes the root maps such paths to such paths and keeps the places where the path turns back. So it permutes the normal
forms with given `(q_i)`, and with it the elements of given length. These automorphisms act transitively on each sphere. So for a random element of `V_l`, given the length `L` of its image, the image is uniform among the reduced words of length `L`.

*Step 3: small cancellation.* Let `w_1, ..., w_K` be the images of the relators, `K <= e^(d h(G) l + O(1))`. For `d < 1/2`, `K` independent elements of `V_l` are pairwise different with probability tending to `1`, so we may take
the relators independent. Then the `w_i` are independent, and given their lengths `L_i` they are uniform reduced words, with `εl < L_i <= l+1` by step 1. Let
`c_i` be the cyclic reduction of `w_i`. Put `t = εl/20`. Up to constants and powers of `l`:
- the probability that some `w_i` loses more than `L_i/10` letters at each end in the reduction is at most `K (2m-1)^(-εl/10)`;
- the probability that two different `w_i, w_j`, or their inverses, share a cyclic subword of length `t` is at most `K^2 (2m-1)^(-t)`;
- the probability that a subword of length `t` occurs at two different places of one cyclic word `c_i^(±1)`, or in `c_i` and in `c_i^-1`, is at most `K (2m-1)^(-t/2)`.

All three tend to `0` if `d` is small enough. Then no `c_i` is a proper power, all `c_i` have length at least `(4/5)εl`, and all pieces are shorter than `t = εl/20 < (1/6)(4/5)εl`. So `T = ⟨X | w_1, ..., w_K⟩` satisfies `C'(1/6)`, with relators
that are not proper powers. So `T` is hyperbolic and torsion-free. By Greendlinger's lemma no generator is trivial in `T` when `l` is large, so `T` is nontrivial, hence infinite. By D. Wise, *Cubulating small cancellation groups*, GAFA 14 (2004)
150--214, `T` acts properly and cocompactly on a CAT(0) cube complex, and by I. Agol, *The virtual Haken conjecture*, Doc. Math. 18 (2013) 1045--1087, such a hyperbolic group is virtually special, so it is residually finite.

Finally `T = G/(M⟨⟨R⟩⟩)` is a quotient of `Q`. This is part 1.

**`d_1 <= d_2`.** In the range of part 1 the group `Q` has a nontrivial finite quotient, and finite groups are in `P`. So the two ranges are disjoint.
