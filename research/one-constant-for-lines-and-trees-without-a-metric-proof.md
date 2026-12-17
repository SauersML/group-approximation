---
rg: 2
id: one-constant-for-lines-and-trees-without-a-metric-proof
kind: route
title: "Use the measure as height; at a height around which the measure changes little on all scales, the relators force that nothing moves; heavy branch points are finitely many and give a finite orbit"
target: one-constant-for-lines-and-trees-without-a-metric
requires: []
---

The notation is that of the claim. `X` is a tree, `[x, y]` the set of points between `x` and `y`, and `m(x, y, z)` the only point in all three sets `[x, y]`, `[y, z]`, `[z, x]`. Two disjoint convex sets are separated by a half-space. For a half-space `h` let `h'` be its complement. *No two half-spaces cross:* one of `h ∩ k`, `h ∩ k'`, `h' ∩ k`, `h' ∩ k'` is empty. The *directions* at a point `x` are the classes of points `y, z ≠ x` with `x` not in `[y, z]`. They are half-spaces. Finitely many points span a finite tree.

We may assume that `ν` has finite support: cut it off and divide by the mass; this changes `|s_*ν - ν|` as little as one likes. We use all the time that `|ν(sA) - ν(A)| <= |s_*ν - ν|/2` for every set `A`.

## 0. Constants

*If `K` satisfies condition 1 of Theorem 1, its subgroups `K'` of index 2 have finite abelianization.* If not, there is a homomorphism `χ` from `K'` onto `Z`. Let `t` be in `K` and not in `K'`, and `χ^t(g) = χ(t^-1 g t)`. If `χ + χ^t ≠ 0`, the transfer gives a map from `K` to `Z` that is not 0. If `χ^t = -χ`, the kernel of `χ` is normal in `K`, and in the quotient `t` inverts the group `Z`, and `t^2` is an element of `Z` that commutes with `t`, so it is 1. The quotient is `D_∞`.

For `K` and each `K'` of index 2 choose the finite set `T = T^-1` of generators that consists of words of length at most 3 in `S` (Schreier); it has at most `4|S|` elements. Because the abelianization is finite, there are finitely many relators in the letters `T` (among them `t t^-1`), of length at most `ℓ`, and a number `κ` such that

    max_t |x_t|  <=  κ max_j | sum over t of e_t(r_j) x_t |      for all real vectors (x_t),            (1)

where `e_t(r)` counts how often the letter `t` occurs in `r`. Then `κℓ >= 1`, and `ℓ >= 2` because of `t t^-1`. Enlarge `ℓ` such that relators of `K` of length at most `ℓ` in `S` show for each map from `S` to `{1, -1}` that does not define a homomorphism on `K` that it does not. Let `ε = max_s |s_*ν - ν|`, and suppose that `ε < 1/(20000 |S| κ ℓ^2)`. We show that `K` has an orbit with at most two points.

## 1. The height lemma

This is the heart. Theorem 1 uses it as it stands, Theorem 2 with a small change. Let `G` be a group with a finite set of generators `T` and with (1). Let `Λ` be a set of functions `q: X -> [0,1]` that is totally ordered by `<=`. The *height* of `q` is `N(q) = ∫ q dν`. Let `[a, b] ⊂ [a', b']` be intervals such that every number in `[a, b]` is a height, and suppose that for `q` in `Λ` with height in `[a', b']` and `t` in `T` the function `tq = q∘t^-1` is again in `Λ`. Let `D_t(q) = N(tq) - N(q)`, and `V_0 = sum over t of |t_*ν - ν|`, `d_0 = max_t |t_*ν - ν|`.

**Lemma.** *Let `V_0 < (b-a)/(12κℓ^2)`, and let `[a - ℓd_0, b + ℓd_0] ⊂ [a', b']`, or `[a', b'] = [0, 1]`. Then there is a height `u` in `[a, b]` such that `N(tq) = u` for all `t` in `T` and all `q` in `Λ` of height `u`. If `[a, b] = [0, 1]`, one can choose `u` in the open interval.*

*Proof.* Let `σ_t` be the measure `|(t^-1)_*ν - ν|`. As `N(tq) = ∫ q d(t^-1)_*ν`, we have `D_t(q) = ∫ q d((t^-1)_*ν - ν)`, so `|D_t(q)| <= d_0/2`. Let `G(q)` be the sum over `t` of `∫ q dσ_t`. It is monotone in `q`, has values between 0 and `V_0`, and for all `q, q_1` in `Λ` and `t`, because `q - q_1` has one sign,

    |D_t(q) - D_t(q_1)|  <=  ∫ |q - q_1| dσ_t  <=  |G(q) - G(q_1)|.

For a closed interval `I` let `V(I)` be the supremum of `G(q) - G(q_1)` over all `q, q_1` with heights in `I`. If `N(q) < N(q_1)`, then `q <= q_1`; so for disjoint intervals the numbers `V(I)` have a sum of at most `V_0`.

*A good height.* Let `A > 3V_0/(b-a)` with `4κℓ^2 A < 1`. There is a `u` in `[a, b]` with `V([u-r, u+r]) <= 2Ar` for all `r > 0`. If not, every `u` in `[a, b]` is the centre of a closed interval `I_u` with `V(I_u) > A|I_u|`. Their interiors cover `[a, b]`; take finitely many, and among them disjoint ones whose threefold enlargements cover `[a, b]` (Vitali). Then `b - a <= 3 sum |I_u| < (3/A) sum V(I_u) <= 3V_0/A`, which is false. The same argument shows that the set of good heights is not contained in a set of two points.

*Nothing moves at this height.* Let `d` be the supremum of `|D_t(q)|` over `t` in `T` and `q` of height `u`. Suppose `d > 0`, and let `r = 2ℓd <= ℓd_0`. For `q_1` with height in `[u-r, u+r]` we have `|D_t(q_1)| <= d + 2Ar`. Let `r_j = t_1 ... t_n` be one of the relators, `n <= ℓ`, and `q` of height `u`. The functions `q_0 = q`, `q_1 = t_n q`, `q_2 = t_(n-1) t_n q`, ... have heights that differ from `u` by at most `ℓ(d + 2Ar) <= r/2 + r/2`, since `2Aℓ <= 2Aκℓ^2 <= 1/2`. So all of them are in `Λ`, with heights in `[u-r, u+r]`. As `q_n = q`, the sum of the numbers `D_(t_(n-i))(q_i)` is 0, and each differs from `D_(t_(n-i))(q)` by at most `V([u-r, u+r]) <= 2Ar`. So

    | sum over t of e_t(r_j) D_t(q) |  <=  2Arℓ  =  4Aℓ^2 d.

By (1) `|D_t(q)| <= 4κℓ^2 A d` for all `t` and all `q` of height `u`. So `d <= 4κℓ^2 A d < d`, a contradiction. So `d = 0`. ∎

## 2. Theorem 2

Here `S`, `κ`, `ℓ` and `e_s` are those of the page `almost-invariant-sets-on-a-line-are-rulers`: `S` need not contain the inverses, relators are words in the letters `s` and `s^-1`, `e_s(r)` is the *sum of the exponents* of `s` in `r`, and

    max_s |x_s|  <=  κ max_j | sum over s of e_s(r_j) x_s |      for all real vectors (x_s).            (2)

Again `κℓ >= 1`. In Section 1 the letters were counted in another way, so the lemma has to be adapted.

Let `X` be an ordered set. Let `Λ` be the set of the functions `q_(x,λ)`, `x` in `X`, `0 <= λ <= 1`, that are 1 below `x`, `λ` at `x`, and 0 above `x`. `Λ` is totally ordered, `g q_(x,λ) = q_(gx,λ)` for `g` in `K`, and all numbers in `[0, 1]` are heights, as `ν` has finite support. (If the support is only countable, cut off first; the theorem has `>=`.)

**Lemma.** *Let `V_0`, the sum of `|s_*ν - ν|` over `s` in `S`, be less than `1/(12κℓ^2)`. Then there is a `u` with `0 < u < 1` such that `N(sq) = N(s^-1 q) = u` for all `s` in `S` and all `q` of height `u`.*

*Proof* (the steps with inverse letters are due to the reviewer). Define `D_s`, `G` and `V` as in Section 1, for `s` in `S` only. Choose `A > 3V_0` with `4κℓ^2 A < 1`, and a `u` in the open interval with `V([u-r, u+r]) <= 2Ar` for all `r > 0`, as there. As `κℓ >= 1`, we have `4Aℓ < 1` and `A < 1/4`. Let `d` be the supremum of `|D_s(q)|` over `s` in `S` and `q` of height `u`. Suppose `d > 0`, and let `r = 2ℓd` and `I = [u-r, u+r]`.

- *One step.* Let `q_1` have its height in `I`. Then `|N(sq_1) - N(q_1)| <= d + 2Ar`. For `q_2 = s^-1 q_1` let `m = |N(q_2) - N(q_1)| = |D_s(q_2)|`. The height of `q_2` differs from `u` by at most `r + m`, so `m <= d + 2A(r + m)`. So in both cases the step is at most `(d + 2Ar)/(1 - 2A) < 2(d + 4Aℓd) < 4d`.
- *The path of a relator stays in `I`.* Let `q` have height `u`. The path of `r_j` from `q` is closed and has at most `ℓ` steps, so each of its points is reached from `q` in at most `ℓ/2` steps, forwards or backwards. So its height differs from `u` by less than `(ℓ/2) · 4d = r`.
- *The sum.* A step from `q_1` to `sq_1` changes the height by `D_s(q_1)`, a step from `q_1` to `q_2 = s^-1 q_1` by `-D_s(q_2)`. Here `q_1` and `q_2` have heights in `I`, so these numbers differ from `D_s(q)` and `-D_s(q)` by at most `2Ar`. All changes add up to 0. So the sum over `s` of `e_s(r_j) D_s(q)` has at most the absolute value `2Arℓ = 4Aℓ^2 d`, and by (2) `|D_s(q)| <= 4κℓ^2 A d`. So `d <= 4κℓ^2 A d < d`, a contradiction.

So `d = 0`. For `q` of height `u` and `q_2 = s^-1 q` let `m = |N(q_2) - u|`. As before `m <= 0 + 2Am`, so `m = 0`. ∎

Now suppose that the sum of the `|s_*ν - ν|` is less than `1/(12κℓ^2)`. By the lemma there is a `u` with `0 < u < 1` such that the set `J` of all `q` in `Λ` of height `u` is mapped into itself by all `s` and `s^-1`, so it is invariant under `K`.

Let `F_1` be the set of the points `y` of the support with `q(y) > 0` for the elements `q` of `J`; this does not depend on `q`, since the elements of `J` are comparable and have the same integral, so they are equal on the support. `F_1` is not empty. Let `p` be its largest point. Then `p` is fixed: `J` contains `q_(p,λ)` for some `λ` with `0 < λ <= 1`, namely `λ = q(p)`. *If `λ < 1`,* this is the only element of `J` that has a value different from 0 and 1 in the support, and any `q_(x,μ)` in `J` equals `λ` at `p`, so `x = p`. So `sp = p`. *If `λ = 1`,* then `q_(p,1)` is the smallest element of `J`, because every `q` in `J` is 1 at `p` and so 1 below `p`. As `s` keeps the order of `J`, `s q_(p,1) = q_(p,1)`. Then `sp = p`, or the two functions `q_(p,1)` and `q_(sp,1)`, which are 1 exactly on the points up to `p` and up to `sp`, are equal; this means the same. So a point of the support is fixed, against the assumption. ∎

## 3. Heavy branch points

Now `X` is any tree, and `ε` is as in Section 0. For `x` in `X` let `λ(x)` be the smallest value of `ν(X \ (d ∪ d_1))` for two directions `d, d_1` at `x` (or fewer). So `λ(x)` is the mass at `x` outside the two heaviest directions. Let `Λ_θ = {x : λ(x) >= θ}`.

**(a)** *`Λ_θ` has at most `1 + (1/θ) log_2(1/θ)` points, for `θ <= 1/4`.* Let `x_0` be a point such that every direction at `x_0` has mass at most `1/2`; it exists in the finite tree spanned by the support. For `x ≠ x_0` in `Λ_θ` let `U_x` be the complement of the direction at `x` in which `x_0` lies. So `ν(U_x) <= 1/2`, and this direction is a heaviest one. Let `E_x` be `U_x` without the heaviest of the other directions. So `ν(E_x) = λ(x) >= θ`. Let `z` be a point. If `z` is in `E_x`, then `x` is in `[x_0, z]`. Let `x` and `y` be two such points, `y` further from `x_0`. Then `y` and `z` are in one direction at `x`, which is not the heaviest in `U_x`, so `ν(U_y) <= ν(U_x)/2`. As all these masses are between `θ` and `1/2`, there are at most `log_2(1/θ)` such points for each `z`. So the sum of all `ν(E_x)` is at most `log_2(1/θ)`.

**(b)** *If `Λ_(1/32)` is not empty, `K` has an orbit with at most two points.* We have `λ(sx) >= λ(x) - ε/2`. The sets `Λ_(1/32 - iε/2)`, `i = 0, ..., 385`, increase, and by (a) with `θ = 1/64` each has at most 385 points, as `385 ε/2 <= 1/64`. So two consecutive ones are equal, and this finite set is invariant under `S`. It spans a finite tree on which `K` acts, and this has a vertex that is fixed or an edge that is preserved. ∎

So from now on `λ(x) < 1/32` for all `x`.

## 4. The spine

**(c)** *There are no three pairwise disjoint half-spaces of mass at least `1/16`.* Otherwise take a point of each. Their median is in none of the three, and they lie in three different directions. So `λ >= 1/16` there.

At `x_0` the two heaviest directions have mass at most `1/2` each and together more than `31/32`. Let `d` be one of them. So `15/32 < ν(d) <= 1/2`. Let `H` be the set of the half-spaces `h` with `1/16 <= ν(h) <= 15/16`. For `h, k` in `H` that are not complements and not equal, either `h` is comparable with `k` or with `k'`, not with both. By (c) "equal to or comparable with" is an equivalence relation on `H` with two classes: `H^+`, which contains `d`, and the set of the complements. `H^+` is totally ordered by inclusion.

*Signs.* If `|g| <= 2ℓ`, then `ν(gd)` is between `1/16` and `15/16`. Let `χ(g) = 1` if `gd` is in `H^+`, and `-1` if not. As `g` respects comparability, `χ(gg') = χ(g)χ(g')` for `|g|, |g'| <= ℓ`. So `χ` satisfies the relators of length at most `ℓ`, and by the choice of `ℓ` it defines a homomorphism on `K`. Let `G` be its kernel, of index at most 2, with the generators `T` of Section 0. Then `d_0 = max_t |t_*ν - ν| <= 3ε` and `V_0 <= 12|S|ε`. If `h` in `H^+` and `t` in `T` are such that `th` is in `H`, then `th` is in `H^+`.

*The functions.* Let `Λ` consist of the indicator functions `1_h`, `h` in `H^+`, and of the functions `q_(x,λ) = 1_(d^-) + λ 1_E`, where `x` is a point with two different directions `d^-` in `H^+` and `d^+` with complement in `H^+`, `E` is the set `X \ (d^- ∪ d^+)`, which contains `x`, and `0 <= λ <= 1`. Since `λ(x) < 1/32`, every direction at `x` except the two heaviest has mass below `1/32`. As `d^-` and `d^+` have mass at least `1/16`, they are the two heaviest, and `ν(E) = λ(x) < 1/32`. *`Λ` is totally ordered.* For two half-spaces this is clear. Let `h` be in `H^+` and `x` as above. If `x` is not in `h`, then `h` lies in one direction at `x`; as it is comparable with `d^-`, and with the complement of `d^+`, it lies in `d^-` or `h ⊃ d^-`, and then `h = d^-`. If `x` is in `h`, the same holds for `h'` and `d^+`, so `h` contains the complement of `d^+`. For two points `x ≠ y` let `y` lie in the direction `e` at `x`. If `e` were contained in `E_x`, the direction at `y` in which `x` lies would contain `d^-_x` and `d^+_x`, and one of `d^-_y`, `d^+_y` would be contained in `e`, which has mass below `1/32`. So `e` is `d^+_x`, say. Then `d^-_x ∪ E_x` lies in one direction at `y`, of mass at least `1/16`; so this is `d^-_y` or `d^+_y`, and since `H^+` is totally ordered it is `d^-_y`. So `q_(x,λ) <= q_(y,μ)`.

*Heights.* All numbers `u` in `[1/8, 7/8]` are heights. Follow in the finite tree of the support the heaviest direction from `x_0`, first `d`, and in the second case the other heavy one. At each point `x` on this way, with `U_x` as in (a), the heaviest direction `d_1` in `U_x` has mass above `ν(U_x) - 1/32`. If `ν(d_1) <= u <= ν(U_x)`, then `u` is the height of some `q_(x,λ)`; note that `ν(d_1) > u - 1/32 >= 1/16`. If `u < ν(d_1)`, go on to the next point of the finite tree in `d_1`; the mass of its `U` is `ν(d_1)`. This ends, as the tree is finite. At `x_0` itself the functions `q_(x_0,λ)` cover the heights between `ν(d)` and 1 minus the mass of the other heavy direction. For `u` above this, use the complements.

*The group.* Let `q` in `Λ` have a height in `[1/10, 9/10]`, and `t` in `T`. Then `tq` is in `Λ`: for half-spaces this is clear, since `d_0` is small. For `q_(x,λ)` the masses of `d^-` and `X \ d^+` are between `1/10 - 1/32` and `9/10 + 1/32`, so their images under `t` are in `H`, and hence in `H^+`.

So the lemma applies to `G`, `[a, b] = [1/8, 7/8]` and `[a', b'] = [1/10, 9/10]`: `ℓd_0 <= 3ℓε <= 1/40`, and `V_0 <= 12|S|ε < (3/4)/(12κℓ^2)`. There is a height `u` such that the set `J` of all `q` in `Λ` of height `u` is not empty and is invariant under `G`.

## 5. The fixed point

The elements of `J` are comparable and have the same integral, so they are equal on the support of `ν`.

*Case 1: some `q` in `J` has a value different from 0 and 1 at a point of the support.* Then `q = q_(x,λ)` with `0 < λ < 1`, and all elements of `J` are of the form `q_(y,λ)` with a set `E_y` that meets the support in the same points, at least one, as `E_x`. For `y ≠ x` the sets `E_x` and `E_y` are disjoint, by the argument above. So `J` has only one element, and `G` fixes `x`.

*Case 2: not.* Let `F_1` and `F_2` be the sets of the points of the support where the elements of `J` are 1 and 0. Both are not empty, as `0 < u < 1`. Some element of `J` is `1_h` with `h` in `H^+`: if `q_(x,λ)` is in `J`, then `ν(E_x) = 0`, or `λ = 0`, or `λ = 1`, and `d^-_x` or `X \ d^+_x` has the same height. So the convex hulls of `F_1` and `F_2` are disjoint. Let `p_1` and `p_2` be the points of these hulls that are next to each other: `p_1` lies in `[f, p_2]` for all `f` in `F_1`, and `p_2` in `[f, p_1]` for all `f` in `F_2`. Let `J_0` be the set of all half-spaces `h` with `1_h` in `J`. These are exactly the half-spaces that contain `F_1` and do not meet `F_2` (two such half-spaces are comparable, because they do not cross), and so exactly those that contain `p_1` and not `p_2`. `J_0` is not empty and invariant under `G`.

*`G` fixes `p_1`.* Let `t` be in `G`, `p = tp_1` and `p' = tp_2`. As `tJ_0 = J_0`, the set `J_0` also consists of all half-spaces that contain `p` and not `p'`. First, `p_1` is in `[p, p_2]`: otherwise `m(p_1, p, p_2) ≠ p_1`, and there is a half-space `h` that contains `p_1` and not this median. Then `h` contains neither `p` nor `p_2`. So `h` is in `J_0`, and hence contains `p`, a contradiction. In the same way `p` is in `[p_1, p']`. Now let `p ≠ p_1`, and let `h` be a half-space that contains `p` and not `p_1`. If `p_2` were in `h`, then `p_1` would be too. If `p'` were not in `h`, then `p` would not be either. So `h` contains `p` and `p'`, and `h'` contains `p_1` and `p_2`. Let `k` be in `J_0`. It contains `p_1` and `p`, and not `p_2` and `p'`. So `h` and `k` cross, and this is impossible. So `p = p_1`.

In both cases `G` fixes a point. As `G` has index at most 2, `K` has an orbit with at most two points. This proves that condition 1 of Theorem 1 implies condition 2. For the converse let `K` act on the set of whole numbers through a map onto `Z` or onto `D_∞`, acting on `Z` by `n -> n + 2` and `n -> 1 - n` in the second case. All orbits are infinite, and the uniform measures on `-m, ..., m` move by at most a constant times `1/m`. ∎

**`R`-trees.** A homeomorphism of an `R`-tree keeps arcs, so it respects betweenness, and the theorem applies.
