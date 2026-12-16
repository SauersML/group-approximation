---
rg: 2
id: finitely-presented-with-unbounded-retreat-depth-proof
kind: route
title: "In a Diestel-Leader graph whoever leaves the finite set of vertices below d points at height N passes a vertex that is nearer to the start by N"
target: finitely-presented-with-unbounded-retreat-depth
requires: []
---

**Notation.** In each tree `T_i` every vertex has one parent ("up") and `q ≥ 2` children ("down"). For a vertex `x = (x_1, ..., x_d)` of `DL_d(q)` let `a_i(x)` be the first common ancestor of `o_i` and `x_i`. It is `m_i = m_i(x)` steps up from `o_i`, and `x_i` is `l_i = l_i(x)` steps down from it. The *level* of `x_i` is `L_i = m_i - l_i`. Since each step raises one level by 1 and lowers another one by 1, `L_1 + ... + L_d = 0` always.

**Lemma 1.** `|x| ≥ (m_1 + ... + m_d) + min m_i + min l_i` for each vertex `x`.

*Proof.* Take a path from `o` to `x` with `T` steps, and let `y_i(s)` be the level of the `i`-th coordinate after `s` steps. In each step exactly one coordinate goes up. So `T` is the sum over `i` of the numbers of steps up of the `i`-th coordinate. The `i`-th coordinate passes `a_i = a_i(x)`; let `t_i` be a time when it is there, so `y_i(t_i) = m_i`. Let `t_j` be the smallest and `t_k` the largest of these times.

*Before `t_i`.* The `j`-th coordinate makes at least `m_j` steps up before `t_j`. For `i ≠ j` the `i`-th coordinate makes at least `m_i - y_i(t_j)` steps up between `t_j` and `t_i`. As the levels at time `t_j` have sum 0, the sum of `-y_i(t_j)` over `i ≠ j` is `y_j(t_j) = m_j`. So all together there are at least `(m_1 + ... + m_d) + m_j` such steps.

*After `t_i`.* If `i ≠ k`, the `i`-th coordinate makes at least `L_i - y_i(t_k)` steps up after `t_k ≥ t_i`. The sum over `i ≠ k` is `-L_k + y_k(t_k) = -L_k + m_k = l_k`.

So `T ≥ (m_1 + ... + m_d) + m_j + l_k`. ∎

**Lemma 2.** Let `N ≥ 1`, and let `x` be a vertex with `m_i = N` for all `i` and `l_i = 0` for some `i`. Then `|x| ≤ (d+1)N`.

*Proof.* We may suppose that `l_1 = 0` and `l_2 ≥ l_3 ≥ ... ≥ l_d`. Since the levels have sum 0, `l_2 + ... + l_d = dN`. The first `j - 2` of these `d - 1` numbers are the largest ones, so

(1)  `l_2 + ... + l_(j-1) ≥ (j-2)N` for `3 ≤ j ≤ d`.

Here is a path from `o` to `x`. For `i ≥ 2`, the `i`-th coordinate first goes up from `o_i` to `a_i` and later down from `a_i` to `x_i`. The number of a phase says which coordinate goes up.

* *Phase 2, `N` steps.* The second coordinate goes up to `a_2`. The first one goes down `N` steps, anywhere.
* *Phase `j`, for `j = 3, ..., d`, `N` steps each.* The `j`-th coordinate goes up to `a_j`. In each step one of the coordinates `2, ..., j-1` goes down one step on its way from `a_i` to `x_i`. These ways have together `l_2 + ... + l_(j-1)` steps, and up to the end of phase `j` only `(j-2)N` of them are used. By (1) there are enough.
* *Last phase, `2N` steps.* The first coordinate goes up `2N` steps, back to `o_1` and on to `a_1 = x_1`. The coordinates `2, ..., d` make their remaining steps down. There are `dN - (d-2)N = 2N` of them.

Together these are `N + (d-2)N + 2N = (d+1)N` steps. ∎

**Proof of item 1.** Let `g` have `m_i = l_i = N` for all `i`.

*Length.* `|g| ≥ (d+2)N` by Lemma 1. Let `x` have the first coordinate `a_1(g)`, the second one `N` steps below `g_2`, and the others as `g`. Then `x` is as in Lemma 2, and `N` steps lead from `x` to `g` (the first coordinate goes down, the second one up). So `|g| ≤ (d+1)N + N`.

*`rd(g) ≥ N`.* Let `F` be the set of all vertices with `m_i = N` and `l_i ≥ 1` for all `i`. It contains `g`, and it is finite because `l_1 + ... + l_d = dN` on it. If a coordinate `x_i` lies strictly below `a_i`, then a step up or down changes `l_i` by 1 and does not change `a_i`. So each step from `F` to a vertex outside `F` leads to a vertex with all `m_i = N` and some `l_i = 0`. By Lemma 2 it lies in `B((d+1)N) = B(|g| - N)`. So the component of `g` in the graph without `B(|g| - N)` is contained in `F` and finite. For `t ≤ N - 1` the ball `B(|g| - t - 1)` is at least as large. So `rd(g) ≥ N`.

*`rd(g) ≤ N`.* From `g`, let the first coordinate go up and the second one down, for ever. After `s ≤ N` steps all `m_i` are `N`, the smallest `l_i` is `N - s`, and Lemma 1 gives length at least `(d+1)N + N - s ≥ (d+1)N`. After `N + s` steps the first coordinate is `s` steps above `a_1(g)`, so `m_1 = N + s`, `l_1 = 0` and the other `m_i` are `N`. Lemma 1 gives at least `dN + s + N ≥ (d+1)N`. So this infinite path stays outside `B(|g| - N - 1)`. ∎

*A remark for item 3.* All vertices of `F` have length at most `(d+2)N`. Indeed some `l_i` is at most `N`. Let this coordinate go up `l_i` steps, to `a_i`, and another one down. This leads to a vertex as in Lemma 2.

**Proof of item 2.** Bartholdi, Neuhauser and Woess (arXiv:math/0601417) show: if all prime powers in the factorization of `q` are at least `d - 1`, then `DL_d(q)` is the Cayley graph of a group `Γ_d(q)` of affine 2 × 2 matrices (Corollary 3.15 for `d = 3` and all `q`, Corollary 3.17 in general), for an explicit finite generating set (Theorem 3.6). Each group with this Cayley graph is of type `F_(d-1)` and not of type `F_d` (Corollary 4.5). Take `d = k + 1` and a prime `q ≥ k`, and apply item 1 for `N = 1, 2, ...`. For `d = 3` the presentation is quoted from Stein and Taback (arXiv:1202.4199, section 1).

**Proof of item 3.** Let `Γ = Γ_d(q)` be as above, with `d = k + 1` and the generating set `S` with Cayley graph `DL_d(q)`. With `Γ` also `Γ × Γ` is of type `F_k`.

*The product generating set.* Let `S_1 = S ∪ {1}` and take all pairs in `S_1 × S_1` except `(1, 1)`. Then `|(g, h)| = max(|g|, |h|)`. Let `|g| ≥ |h|`, say. Follow in the second factor an infinite path that starts at `h` and visits infinitely many elements, and keep `g`. All lengths on the way are at least `|g| = |(g, h)|`. So `rd((g, h)) = 0`.

*The sum generating set.* Take `S × {1}` and `{1} × S`. Then `|(g, h)| = |g| + |h|`. Let `g` be as in item 1. A path from `(g, g)` that visits infinitely many elements must leave the finite set `F × F`. In the step in which it leaves only one factor changes. So it comes to a pair of an element of length at most `(d+1)N` and an element of `F`, which by the remark has length at most `(d+2)N`. The sum is at most `(2d+3)N = |(g, g)| - N`. As above, `rd((g, g)) ≥ N`. ∎

**Proof of item 4.** `Γ = Γ_3(q)` is metabelian, so it is amenable and has at most two ends. It contains an infinite group in which every element has finite order (the matrices with first entry 1), so it is not virtually cyclic, and it has exactly one end. As `Γ` is finitely presented, its connection thickness is bounded for each finite generating set (Brieussel–Gournay, arXiv:1606.02506, Theorem 1.2). By item 3 of `tidy-walks-through-one-ended-groups` a spiral exists only if the retreat depth is bounded. ∎

**On Question 9.5 of Brieussel and Gournay.** Let `d ≥ 3`. The levels give a homomorphism from `Γ_d(q)` onto the group `Q` of all `v` in `Z^d` with coordinate sum 0. (On the matrices, up to signs, it is given by the exponents of the first entry.) Its kernel consists of the matrices with first entry 1. The generators go to the vectors `e_i - e_j`. For this generating set the length of `v` is the sum of its positive coordinates. If `v ≠ 0`, take `i` with `v_i > 0` and `j` with `v_j < 0`; then `v + e_i - e_j` is longer by 1. So each element of `Q` lies on a path to infinity on which the length grows, and all retreat depths in `Q` are 0. As `Q ≅ Z^(d-1)` is finitely presented with one end, it has connected spheres. But `Γ_d(q)` has unbounded retreat depth.

**Checks by computer.** The length and the retreat depth in item 1, the bound in Lemma 2 (it is attained) and the length formula of Stein and Taback were compared with an exact breadth-first search for `(d, N) = (2,1), (2,2), (2,3), (2,4), (3,1), (3,2), (4,1)`. The search runs on the types `(m_i, l_i)`. This is enough for all `q ≥ 2`, because paths of types lift to the graph. The proof does not use this.
