---
rg: 2
id: circle-actions-move-every-measure-off-finite-orbits-proof
kind: route
title: "Lift the action to the line, see that almost all displacements of a point are those of a character, and use the ruler lemma for its kernel"
target: circle-actions-move-every-measure-off-finite-orbits
requires:
  - almost-invariant-sets-on-a-line-are-rulers
---

"The ruler page" is the proof page of `almost-invariant-sets-on-a-line-are-rulers`. We use its Section 1, the Lemma with its proof and the numbers `θ = 1/(2κℓ+2)`, `M = 5ℓ/4`; its formulas (1) to (6); and the covering argument of its Section 2. `S^± = S ∪ S^-1`.

**Finite orbits.** `K` acts on a finite orbit with `q` points by rotations of the cyclic order, so by a character with values in `(1/q)Z/Z`, and the stabilizer of each point of the orbit is the kernel of this character. Its value at `g` is the rotation number of `g`, so it is the same character `χ` for all finite orbits of one action. So, if there are finite orbits, `Ω_f` is the set of the fixed points of the kernel `K_χ`, and it is closed. If `K` is perfect, `χ = 0`.

## 1. Perfect groups

*The numbers `c_(sj)`.* `K` is perfect, so the vectors `(e_s(r))_s` of all relators `r` generate the group `Z^S`, and finitely many of them do. From the equation for the `c_(sj)` we get `x_s = sum over j of c_(sj) (sum over s' of e_(s')(r_j) x_(s'))`, which is (1).

*The covering line.* Let `Ω` be circularly ordered, `ν` a finite measure with countable support (or `Ω` the circle and `ν` a Borel measure), and `ν(Ω) = 1`. Cut `Ω` at a point, and put copies of the resulting ordered set one after the other, one for each integer. This is an ordered set `Ω'` with a shift `T`, and `Ω'/T = Ω`. (For the circle it is the line.) Every `g` in `K` lifts to an order-preserving bijection of `Ω'` that commutes with `T`; two lifts differ by a power of `T`. Lift `ν` to `ν'`. This measure is infinite, so we count from a base point `o`, as for the line on the ruler page: `N(t) = ν'[o, t)` for `t >= o`, and `N(t) = -ν'[t, o)` for `t < o`. So `N(t') - N(t) = ν'[t, t')` for `t < t'`, and `N(Tt) = N(t) + 1`. The Lemma and its proof use nothing else about `N`.

Let `t_0` in `Ω` be a point that is not fixed by `K`, with `ν[t_0, t') > 0` for all short intervals to its right. We look for a window `J'` that contains `t_0` with

    |s_*ν - ν|(J')  >=  ν(J') / (10 κ ℓ^2)      for some s in S^±.                          (7)

Let `c = 1/(10κℓ^2)`. If `|s_*ν - ν|(Ω) >= c` for some `s`, take `J' = Ω`. So let `|s_*ν - ν|(Ω) < c` for all `s` in `S^±`.

Choose a point over `t_0` and call it `t_0` too. For each `s` in `S` choose the lift `s'` with `-1/2 < α_s <= 1/2`, where `α_s = N(s't_0) - N(t_0)`. For `s^-1` take the inverse of `s'`. For these lifts `τ(t) = N(s't) - N(t)` does not change if `t` is replaced by `Tt`. By (3) `|τ(t) - τ(t')| < c` for all `t, t'`, since one may assume `t <= t' < Tt`. Follow the word `r_j` with these lifts from `t_0`. It ends at `T^k t_0` for an integer `k = k_j`, and as in the Lemma

    | k_j - sum over s of e_s(r_j) α_s |  <=  2ℓc.                                         (8)

So `α_s` differs from the integer `sum over j of c_(sj) k_j` by at most `2κℓc = 1/(5ℓ) <= 1/5`. As `-1/2 < α_s <= 1/2`, this integer is 0, and `|α_s| <= 1/(5ℓ)`. For the inverses we get at most `1/(5ℓ) + c <= 3/(10ℓ)`. So the number `D` of the Lemma, for the lifts, is at most `3/(10ℓ)`, and `MD <= 3/8`.

It is positive: some `s` in `S` moves `t_0` in `Ω`, so `s't_0 ≠ t_0`, and `s'` or its inverse moves `t_0` to the right.

Now the proof of the Lemma applies in `Ω'`. The only new point is that the path of `r_j` ends at `T^k t_0`. It stays in the window `J`, so `|k| <= MD < 1` and `k = 0`. We get an `s` with `|s_*ν' - ν'|(J') > θD`, and `ν'(J') <= 2MD <= 3/4 < 1`. So `J'` is shorter than one turn, it is mapped injectively to `Ω`, and (7) holds for its image, by (6).

*Covering.* The windows are arcs, or all of `Ω`. If one of them is `Ω`, it is enough alone. Otherwise the remark on coverings on the ruler page holds for arcs: lift all arcs through a point `x` to convex sets through one point over `x`; two of them, the one that reaches farthest to the left and the one that reaches farthest to the right, cover the others. The rest is as there: almost every point that is not fixed has mass directly to its right, countably many windows are enough, and the factors are 2 for the covering and 2 for `S^±`. This gives `C = 40κℓ^2`. ∎

## 2. (a) implies (b)

Choose the relators `r_1, ..., r_m` such that their exponent vectors generate the group of the exponent vectors of all relators. Then a vector `x` in `(R/Z)^S` with `sum over s of e_s(r_j) x_s = 0` in `R/Z` for all `j` is a character of `K`. And (1) holds for some `κ`, as `K` has finite abelianization.

*Almost characters are close to characters.* *There is a `δ_0 > 0` such that: if `α` is in `R^S`, and all `sum over s of e_s(r_j) α_s` are at distance at most `δ <= δ_0` from integers `k_j`, then there is a character `χ` with `α_s` at distance at most `κδ` from `χ(s)` modulo `Z`.* The linear map `A: R^S -> R^m`, `x -> (sum over s of e_s(r_j) x_s)_j`, has whole entries. So its image is a rational subspace, and the integral vectors outside it have a distance from it that is bounded from below. If `δ_0` is small enough, `k = (k_j)` lies in the image, `k = Ax`. By (1) `|α - x| <= κδ`, and `x` modulo `Z` is a character.

*Generators of the kernels.* For each of the finitely many characters `χ` let `K_χ` be its kernel, and `S_χ` a finite generating set of `K_χ`, consisting of words in `S^±` of length at most `p`, with one `p` for all `χ`. By (a) there are relators for `S_χ` and numbers `ℓ_χ, κ_χ` as on the ruler page. Let `ℓ'` be the largest `ℓ_χ`, and `c' > 0` the smallest `1/(10 κ_χ ℓ_χ^2)`.

Let now `c > 0` be small, how small depends only on what we have fixed so far. Let `ν(Ω) = 1`. If `|s_*ν - ν|(Ω) >= c` for some `s` in `S`, then (b) holds with `C = 1/c`. So let all these numbers be smaller than `c`. Let `t_0` be a point as above, not in a finite orbit. Choose the lifts `s'` and the numbers `α_s` as above. By (8) and the remark on almost characters there is a `χ` such that `α_s` is within `2κℓc` of `χ(s)` modulo `Z`, for all `s` in `S`. An element `g` of `S_χ` is a word of length at most `p`, and `χ(g) = 0`. So there is a lift `g'` of `g` for which `N(g't_0) - N(t_0)` is at most `p(2κℓc + 2c)` in absolute value, and `N(g't) - N(t)` varies by at most `pc`. If `c` is small, these numbers are smaller than `1/(10ℓ')`. As `t_0` is not in a finite orbit, it is not fixed by `K_χ`, which has finite index. So the proof for perfect groups, from "It is positive" on, applies to `K_χ` with the generators `S_χ`: there are a window `J'` that contains `t_0`, and a `g` in `S_χ^±`, with

    |g_*ν - ν|(J')  >=  c' ν(J').

*From `g` back to `S`.* Let `g = s_n ... s_1`, `n <= p`. Then `g_*ν - ν` is the sum over `i` of the images of `(s_i)_*ν - ν` under `g_i = s_n ... s_(i+1)`. So `|g_*ν - ν|(J') <= sum over i of |(s_i)_*ν - ν|(g_i^-1 J')`. Choose finitely many windows that cover all but `ε` of the points in question, each point at most twice. For fixed `χ`, `g` and `i` the sets `g_i^-1 J'` also contain each point at most twice. So the sum over all windows is at most `2p · (sum over χ of |S_χ^±|) · max over s of |s_*ν - ν|(Ω)`. This proves (b) with

    C  =  max( 1/c,  (2p/c') · sum over χ of |S_χ^±| ).  ∎

## 3. (b) implies (a)

Suppose that (a) is false for the character `χ`: `K_χ` has infinite abelianization. If `χ` has infinite order, `K` itself maps onto `Z`, and we take `χ = 0` instead. If `χ` has finite order, `K_χ` has finite index, so it is finitely generated, and it maps onto `Z`. So let `q` be the order of `χ`, and let `K_χ` act on an open interval `I` through a map onto `Z`, by a translation of `I = R`. The action of `K` that is induced from this one is on the product of `K/K_χ`, a cyclic group with `q` elements, and `I`, that is, on `q` intervals. Put them around the circle in the cyclic order of `K/K_χ = χ(K)`, and add `q` points between them. This is an action of `K` on the circle by homeomorphisms that preserve the orientation. The `q` points form a finite orbit; all other orbits are infinite. Such an orbit has finite sets that hardly move: choose representatives `g_1, ..., g_q` of `K/K_χ`, and take the points `g_i x` with `x` in a long interval of the orbit of `K_χ` in `I`; a generator `s` carries `g_i x` to `g_j k x` with `k = g_j^-1 s g_i` in `K_χ`, one of finitely many elements. So (b) fails. ∎

*The group `P`.* In `P` let `x = a^2`, `y = b^2`, `z = (ab)^2`. They commute, `a` inverts `y` and `z`, and `ba = x^-1 y z^-1 ab` (shown on the ruler page). So `b a b^-1 = x^-1 y z^-1 a`, and the kernel of `a -> 0`, `b -> 1/2` is generated by `a`, `y` and `z`. It is the semidirect product of `<y, z> = Z^2` with the infinite cyclic group `<a>`, and `a -> 1`, `y, z -> 0` is a map onto `Z`.

## 4. The bounded Euler class

We use the theorem of Ghys: two actions have the same class in `H^2_b(K; Z)` exactly if they are semi-conjugate. So the integral class is 0 exactly if there is a common fixed point.

*Let `K` be as in (a), and let the real class be 0.* By the exact sequence `H^1(K; R/Z) -> H^2_b(K; Z) -> H^2_b(K; R)` the integral class comes from a character `χ`. On `K_χ` it is 0, so `K_χ` has a fixed point. As `K_χ` has finite index, the orbit of this point under `K` is finite. *Conversely,* let there be a finite orbit, with the character `χ`. Then `K_χ` has a fixed point, so the real class is 0 on `K_χ`. The restriction from `H^2_b(K; R)` to a subgroup of finite index is injective, so the real class of `K` is 0.

*The circles `R / nZ`.* The translation number on `R`, divided by `n`, is a quasi-morphism on `K` with a defect at most a constant times `1/n`, and its coboundary represents the real bounded Euler class. For `n >= 2` the element `z` acts as a rotation that is not trivial, so there is no fixed point. For `n = 1` a fixed point would give a homomorphism from `K` to the translations by integers that is not trivial on `z`, but `K` is perfect. ∎

## 5. The uses

*Nearly isometric actions.* Let `ν` be the length. Then `|s_*ν - ν|(J') <= (η/(1-η)) ν(J') < ν(J')/(10κℓ^2)` for every arc `J'` and every `s` in `S^±`. So (7) is false for every `t_0`, and every point is fixed.

*Certificate.* If a point `p` is moved, push the counting measure of `F` to its orbit by `g -> gp`. No point of the orbit is fixed, and the image `ν` of the measure satisfies `|s_*ν - ν| <= |sF △ F|`.

*Foliations.* The fundamental group of an integral homology sphere is perfect. ∎
