---
rg: 2
id: index-of-surface-group-products-has-a-polygon-price
kind: claim
title: "Matrices that imitate a product of two surface groups of genus g and h and carry the index m have relation errors whose squared Frobenius norms add up to at least 8 pi^2 tan(pi/4g) tan(pi/4h) |m|, up to a factor that tends to 1 with the errors, and this is sharp: the price is set by the regular polygon with 4g sides"
distinct_from:
  imitating-four-commuting-moves-costs-8-pi-squared: "That finds the price 8 pi^2 for Z^4, which is the case g = h = 1 here, and prices for Z^(2k). This shows that the price is not the same for all groups with an index in dimension 4, and finds it for products of surface groups."
---

**The question.** Four almost commuting matrices can carry a whole number, the index, that commuting ones never have. In the limit of small errors this costs at least `8 pi^2` for each unit, counted as the sum of all squared errors (`imitating-four-commuting-moves-costs-8-pi-squared`). `8 pi^2` is the energy of one instanton. So is this the price of every index in dimension 4, whatever the group is?

**The answer is no.** With its usual generators and relations, the group of a product of two surfaces does it for less, and how much less is a question of school geometry: how much area can one enclose with a given number of sides?

**Definitions.** `Gamma_g` is the group of a closed surface of genus `g`, with the generators `a_1, b_1, ..., a_g, b_g` and the single relation `[a_1,b_1] ... [a_g,b_g] = 1`, `[a,b] = a b a^(-1) b^(-1)`. An *imitation* of `Gamma_g x Gamma_h` of size `n` consists of unitary `n x n` matrices `U_s` for the `2g` generators `s` of the first group and `V_t` for the `2h` generators `t` of the second one. Its *errors* are

    R_1 - 1,   R_2 - 1,   U_s V_t - V_t U_s   for all s and t,

where `R_1`, `R_2` are the values of the two long relations. Let `e` be the largest operator norm of an error, and `Z` the sum of the squares of the Frobenius norms of all `2 + 4gh` errors. If `e` is smaller than a constant, a vector bundle over the product of the two surfaces belongs to the matrices, and the *index* `m` is the integral of the second part of its Chern character. It is a whole number, and 0 if there is no error. (Section 1 of the proof.)

**Theorem.** Let `g, h >= 1`. The constants `C` and `e_0 > 0` depend on `g` and `h`, not on `n`.

1. If `e < e_0`, then

        Z  >=  (1 - C e) 8 pi^2 tan(pi/4g) tan(pi/4h) |m|.

2. This is sharp: for every `d > 0` there are imitations with `m != 0`, `e < d` and `Z <= (1 + d) 8 pi^2 tan(pi/4g) tan(pi/4h) |m|`. They can be chosen such that both long relations hold exactly.

![The price of an index falls with the genus](../notes/index/polygon-price.svg)

| Group | Polygon | Price per unit |
|---|---|---|
| `Z^2 x Z^2` | square | `8 pi^2 = 78.96` |
| genus 2 times `Z^2` | octagon | `8 pi^2 (sqrt 2 - 1) = 32.70` |
| genus 3 times `Z^2` | 12 sides | `8 pi^2 (2 - sqrt 3) = 21.16` |
| genus 2 times genus 2 | two octagons | `8 pi^2 (sqrt 2 - 1)^2 = 13.55` |
| large genus `g` times `Z^2` | almost a circle | about `2 pi^3/g` |

**The idea.** Fix one generator `t` of the second group. Walk along the relation of the first group, `4g` steps, and note after each step how much `V_t` has changed, as an arrow. If the relation holds, one returns to the start, so the arrows form a closed polygon with `4g` sides. Two generators `t`, `t'` give two such polygons, or, taken together as the two coordinates of a point, one polygon in a plane. The errors are the lengths of its sides. The index is its *area*. For `Z^2` the relation has 4 steps, and the best polygon is the square. The arrows of one generator appear twice, but the second time they may be turned, because the matrices of the first group need not commute with each other. For `g >= 2` this makes the regular `4g`-gon possible, and no polygon with `4g` sides has more area for its sides. A surface of genus `g` is glued from exactly this polygon.

**A small cheap example.** Take genus 2 times `Z^2`, `N` large, and the functions `f(s,p,r)` with `s` in `Z/4` and `p, r` in `Z/N`. So `n = 4N^2`. Let `q = e^(2 pi i/N)`. For a Gaussian integer `z` let `x(s)` and `y(s)` be the real and the imaginary part of `i^s z`, and let

    (U_(a_1) f)(s,p,r) = q^(x(s) p + y(s) r) f(s+1, p, r)     with z = 1,
    (U_(b_1) f)(s,p,r) = q^(x(s) p + y(s) r) f(s-1, p, r)     with z = 1 - i,
    U_(a_2) and U_(b_2) in the same way with z = -1 and z = -1 + i,
    (V_c f)(s,p,r) = f(s, p+1, r),        (V_d f)(s,p,r) = f(s, p, r+1).

Both long relations hold exactly. The arrows are the sides of the octagon with the sides `1, 1+i, i, -1+i, -1, -1-i, -i, 1-i`, which has the area 7. The index is 28 or -28, seven for each of the four values of `s`. The total `Z` tends to `4 pi^2 * 4 * (1 + 2 + 1 + 2) = 96 pi^2`. This is `8 pi^2 * 3/7` for each unit, and `3/7 = 0.4286` is not far from the best value `sqrt 2 - 1 = 0.4142`. The octagons with the sides `3, 2+2i, ...` and `7, 5+5i, ...` give 0.4146 and 0.41423.

**What it says.**
- *The price of an index is not a constant of nature.* For products of surface groups with their usual presentations it can be computed, and it is as small as one likes for large genus.
- *A price belongs to a presentation, not to a group alone.* Write each relation `ac = ca` of `Z^4` as a chain `ac = u_1, u_1 = u_2, ..., u_k = ca` with new generators, and the price falls to at most `8 pi^2/(k+1)`. List one generator `k` times, and it grows to at least `sqrt(k) 8 pi^2` (Section 5 of the proof). So prices can be compared only between presentations of the same style, as in the table.
- *One way to read the formula.* For these groups the price is `8 pi^2` divided by `cot(pi/4g) cot(pi/4h)`. Each factor is the norm of the product of two 1-dimensional classes on one surface, with each generator counted once and all unitary twists allowed. This norm is the isoperimetric constant of the polygon.

**Who can use this.**
- *Stability of groups and matrix models.* The theorem says how small the relation errors of an imitation of these groups must be before the first obstruction of dimension 4 disappears, and which matrices carry this index at the lowest cost.
- *Physics.* Fields with a topological charge on a product of two surfaces, seen through few loops: the energy that these loops notice can be far below the energy of the field, which is at least `8 pi^2` per unit of charge.

**Open.**
- Can one come as close to the price with the index 1? The matrices in part 2 have some large index. For `g = h = 1` the answer is yes, for every index (page on `Z^4`).
- What is the price for other groups, for example for the groups of closed 4-manifolds with negative curvature? Is it always `8 pi^2` divided by the norm of a twisted cup product, taken for the given presentation?
- Which number that belongs to the group alone, and not to a presentation, stands behind these prices?
- What is the price in dimension 6, for products of three surface groups?

**Literature** (2026-12-16; two web searches for this page, excerpts only, besides those on the page for `Z^4`). That the regular polygon has the largest area for a given sum of squares of the sides is classical (a discrete form of Wirtinger's inequality). Related, but with the largest value of a cocycle in place of a sum of squares: the simplicial volume of closed manifolds covered by a product of two hyperbolic planes (arXiv:math/0703587) and the sharp bounds for the Euler numbers of flat bundles on products of surfaces (Bucher and Gelander, arXiv:0902.1215). Dadarlat and Glebe (arXiv:2509.23950) study the Chern classes of almost representations; their examples are for `Z^d` and Heisenberg groups. We found no statement on the size of the errors for surface groups.
