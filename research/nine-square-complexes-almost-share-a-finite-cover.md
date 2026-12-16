---
rg: 2
id: nine-square-complexes-almost-share-a-finite-cover
kind: claim
title: "Two complexes made of nine squares have the same universal cover and no common finite cover, but for every n a finite complex covers both except at a share 1 - ((n-1)/(n+1))^2 of its vertices"
distinct_from:
  matrix-type-bmw-lattices-are-sofic: that proves soficity of the group of the twisted complex, by windows; this writes the windows down as explicit finite complexes and compares the twisted complex with a product of two graphs.
  amenable-mod-kernel-lattices-almost-cover-products: that is the general theorem, without formulas; this is one example that can be checked by hand.
---

**The two complexes.** Each has one vertex, three horizontal loops `h_0, h_1, h_2`, three vertical loops `v_0, v_1, v_2`, and nine squares, one for each pair `(i,j)` of numbers modulo 3. All loops are directed.

| | bottom | left | top | right |
|---|---|---|---|---|
| twisted complex `X` | `h_i` | `v_j` | `h_(i+j)` | `v_(i-j)` |
| product `Y` | `h_i` | `v_j` | `h_i` | `v_j` |

`Y` is the product of two bouquets of three circles. `X` is the complex of a lattice of Bondarenko, D'Angeli and Rodaro (Caprace, https://arxiv.org/abs/1709.05949v3, Proposition 4.6), written with numbers: his `a, b, c` are `h_0, h_1, h_2` and his `x, z, y` are `v_0, v_1, v_2`.

**Statement.**

1. The universal cover of `X` and of `Y` is the product `T_6 x T_6` of two 6-regular trees.
2. `X` and `Y` have no common finite cover.
3. For every `n >= 1` there are finite graphs `A`, `B` with `(n+1) 3^n` vertices each, and cellular maps `f : A x B -> X` and `g : A x B -> Y`, such that both maps are injective on the link of every vertex, and both are isomorphisms on the links of
   all vertices except a share `1 - ((n-1)/(n+1))^2`.

So `X` and `Y` have almost common finite covers in the sense of `almost-common-covers-transfer-soficity`. The share of mistakes is at most 10, 5 and 1 percent for `n = 38, 78, 398`.

**The formulas.** `A` has the vertices `(s,u)` with `0 <= s <= n` and `u = (u_1,...,u_n)` modulo 3. `B` has the vertices `(r,c)` with `0 <= r <= n` and `c = (c_0,...,c_(n-1))` modulo 3. Three edges leave each vertex of `A` with `s < n`, one for each number `w` modulo 3, and three
edges leave each vertex of `B` with `r < n`, one for each number `d`:

```text
(s,u) -> (s+1,u') :   p_0 = w,   p_r = p_(r-1) + u_r,         u'_r = p_(r-1) - u_r       (r = 1,...,n)
(r,c) -> (r+1,c') :   q_0 = d,   q_(s+1) = c_s - q_s,         c'_s = c_s + q_s           (s = 0,...,n-1)
```

The map `g` sends the edge `w` to `h_w` and the edge `d` to `v_d`. The map `f` sends (edge `w` at `(s,u)`) x `(r,c)` to `h_i` with `i = p_r + c_s`, and `(s,u)` x (edge `d` at `(r,c)`) to `v_j` with `j = u_(r+1) + q_s`.

**In words.** Seen from one floor of `B`, the graph `A` carries a labelling of its edges by three colours, and going up one floor changes the colours by the rule of `X`. All mistakes are on the lowest and the highest floors, where edges are missing.

**What it does not say.** The building has `(n+1)^2 9^n` vertices, and we do not know the smallest one with a given share of mistakes. The recipe uses the two heights, that is, a map of the fundamental group of `X` onto `Z^2`. A simple group has no such map, so the recipe does not apply to the lattices of
Burger and Mozes.
