---
rg: 2
id: locally-finite-by-nilpotent-borel-actions-hyperfinite
kind: claim
title: Every Borel action, free or not, of a wreath product L wr Q with L locally finite and Q locally virtually nilpotent has a hyperfinite orbit equivalence relation; finite subgroups may grow almost as fast as a tower of exponentials
distinct_from:
  borel-amenable-iff-measure-hyperfinite: that is about hyperfiniteness outside a null set for each measure; this is about hyperfiniteness at every point, for certain groups.
  borel-structurability-invariants-are-bernoulli-base-blind: that is about invariants of free Borel actions of one group; this proves that all Borel actions of certain groups are hyperfinite.
---
**Status.** Proved by hand on 2026-12-16, with the whole proof below. **No second reader has checked it yet**, and there is no Lean proof. So there is no route to this claim yet.

**The question behind it.** In 1984 B. Weiss asked whether the orbit equivalence relation of every Borel action of a countable amenable group is hyperfinite, that is, an increasing union of Borel equivalence relations with finite classes. The English Wikipedia page "Hyperfinite equivalence relation" (revision 1351515966 of 28 April 2026) calls this "still an open problem". This page does not settle it. It settles it for a class of groups that contains `Z/2 wr Z^d` for all `d`, and for all their actions.

## Statement

Let `Γ` be a group with a finite symmetric generating set `S` that contains 1, let `|g|` be the word length and `B(n)` the ball of radius `n`. Let `N` be a normal subgroup of `Γ` that is locally finite, let `Q = Γ/N`, and let `B_Q(n)` be the image of `B(n)`. Then `N ∩ B(n)` generates a finite group; let `h(n)` be its order. Let `log* m` be the number of times one has to take `log_2`, starting from `m`, to come to a number at most 1.

**Theorem 1.** Suppose that `Q` has polynomial growth and that `liminf log* h(n) / n = 0`. Then there is a number `D` such that every Borel action of `Γ` on a standard Borel space, free or not, has Borel asymptotic dimension at most `D - 1`. In particular its orbit equivalence relation is hyperfinite. If `|B_Q(n)| <= a n^b` for all `n >= 1`, then `D = 5^(b+1)` will do.

**Theorem 2.** Let `Γ` be a countable group that is the union of an increasing sequence of finitely generated groups as in Theorem 1. Then every Borel action of `Γ` has a hyperfinite orbit equivalence relation. This holds for the following groups. Here `Q` is a countable group whose finitely generated subgroups are virtually nilpotent, for example any countable abelian group.

1. `L wr Q`, and more generally `L^(Y) ⋊ Q`, for every countable locally finite group `L` and every countable `Q`-set `Y`. (`L^(Y)` is the group of finitely supported functions from `Y` to `L`.)
2. `FSym(Y) ⋊ Q`, where `FSym(Y)` is the group of permutations of `Y` that move finitely many points.
3. Every countable group `Γ` with a normal abelian torsion subgroup `N` such that `Γ/N` is isomorphic to `Q`.
4. Every countable group `Γ` with a normal soluble subgroup `N` of finite exponent such that `Γ/N` is isomorphic to `Q`.

**What was known.**
- Free Borel actions of `Z/2 wr Z`: C. Conley, S. Jackson, A. Marks, B. Seward and R. Tucker-Drob, *Borel asymptotic dimension and hyperfinite equivalence relations* (Duke Math. J. 172 (2023), arXiv:2009.06721), with a list of further groups. They write that locally finite groups as factors in the middle of the normal series would need "a different method", because their packing lemma fails for many locally finite groups.
- All Borel actions of polycyclic groups: the same paper. Locally nilpotent groups: S. Schneider and B. Seward. Growth up to `exp(O(r^γ))` with `γ` about 0.15: J. Grebík, A. Marks, V. Rozhoň and F. Shinko (arXiv:2608.22565, August 2026). They write that for `Z/2 wr Z` "it is left open whether all (in particular non-free) Borel actions of that group are hyperfinite".
- For `Z/2 wr Z` there is a second way: see "Another proof" below, with a theorem on commuting maps from August 2026.
- We found no earlier answer for the actions that are not free, and none for `Z/2 wr Z^d` with `d >= 2`. We searched the web and the sources of the papers named here, and of arXiv:2609.17177, 2609.26954, 2609.34068, 2612.04544, 2612.23305 and 2612.23502.

**The idea.** On a graph of polynomial growth one builds clusters from a Borel colouring with finitely many colours. The group `Γ` has exponential growth in general, but modulo a finite subgroup `H` of `N` it looks like `Q` inside a ball. So we colour the `H`-orbits. Two things go wrong: `H` is not normal, so every step of the construction loses a little of the invariance under `H`; and the number of colours depends on `H`. The second loss is small. Colours can be reduced from `C` to a constant in about `log* C` steps (N. Linial's method from distributed computing). So `H` can be chosen so large that it outlives the whole construction. Points with a stabilizer need no extra care, because "different" is replaced everywhere by "in different `H`-orbits".

## Proof of Theorem 1

**Notation.** Let `H_l` be the group generated by `N ∩ B(2l)`, for `l = 0, 1, 2, ...`. It is finite, `H_0 = 1`, and `H_l ⊂ H_(l+1)`. If `|w| <= k` then `w H_l w^(-1) ⊂ H_(l+k)`, because `|w g w^(-1)| <= 2l + 2k` for `g ∈ N ∩ B(2l)`.

Let `Γ` act on `X` by Borel maps. A function `φ` on `X` is *`l`-invariant* if `φ(hx) = φ(x)` for `h ∈ H_l`. A set is `l`-invariant if its indicator function is.

**(0)** *If `φ` is `(l+k)`-invariant and `|w| <= k`, then `x -> φ(wx)` is `l`-invariant*, since `φ(whx) = φ((whw^(-1))wx) = φ(wx)`.

Fix `r >= 1`. We look for a Borel equivalence relation `F` on `X`, whose classes have bounded diameter, such that every ball of radius `r` meets at most `D` classes, where `D` does not depend on `r`. This is one of the two equivalent definitions of Borel asymptotic dimension at most `D - 1` (Lemma 3.1 of arXiv:2009.06721, numbered as it is cited in arXiv:2608.18439, condition (1)). Distances in `X` are those of the graph with edges `{x, sx}`, `s ∈ S`.

**Choice of k.** Let `D = 5^(b+1)`. There are infinitely many `i` with `|B_Q(5^(i+1))| <= D |B_Q(5^i)|`: otherwise `|B_Q(5^i)|` would grow at least like a constant times `5^((b+1)i)`. Take such an `i` with `k = 2·5^i >= r`. So

    |B_Q(5k/2)| <= D |B_Q(k/2)|.                                   (1)

Let `Δ = |B(k)|`. Let `T` be a large number, to be chosen in Step 3. Write `x ≈ y` if `H_T x = H_T y`.

A function `c` on `X` is *good* if `c(x) ≠ c(wx)` whenever `|w| <= k` and not `wx ≈ x`.

**Step 1. A good Borel `T`-invariant colouring with `C_0 = |H_T| Δ + 1` colours.** The space `X/H_T` of `H_T`-orbits is a standard Borel space, since `H_T` is finite. Join two different orbits `z, z'` if `wx ∈ z'` for some `x ∈ z` and `|w| <= k`. This is a Borel graph. Fix `x_0 ∈ z`. All neighbours of `z` are of the form `H_T w g x_0` with `|w| <= k` and `g ∈ H_T`, so the degree is at most `|H_T| Δ`. By Kechris, Solecki and Todorcevic (Proposition 4.6 of *Borel chromatic numbers*, 1999) it has a proper Borel colouring with `C_0` colours.

**Step 2. Fewer colours.** *Let `c` be a good Borel `l`-invariant colouring with `C >= 2` colours, `l >= k`. Then there is a good Borel `(l-k)`-invariant colouring `c'` with at most `(2Δe)^2` colours, where `e = ⌈log_2 C⌉`.*

Take a prime `p` with `Δe < p <= 2Δe`. There are `p^(e+1) > C` polynomials of degree at most `e` over the field with `p` elements. Give each colour `i` its own polynomial `g_i` and let `S_i = {(t, g_i(t))}`, a set of `p` pairs. For `i ≠ j` the sets `S_i` and `S_j` have at most `e` common elements. So no `S_i` is covered by `Δ` others. Let `c'(x)` be the least element of `S_(c(x))` that is in none of the sets `S_(c(wx))` with `|w| <= k` and `c(wx) ≠ c(x)`. The colours are pairs, so there are at most `p^2` of them. By (0), `c'` is `(l-k)`-invariant. To see that it is good, let `|w| <= k` and not `wx ≈ x`. Then `c(x) ≠ c(wx)`. So `c'(x)` is not in `S_(c(wx))`, and `c'(wx)` is. ∎

Iterate. There are constants `C*` and `R_0` that depend only on `Δ`, such that after at most `R = 2 log*|H_T| + R_0` steps at most `C*` colours are left. (For large `C` two steps lead from `C` to at most `log_2 C`. And `log*(|H_T|Δ + 1) <= log*|H_T| + ` a constant that depends on `Δ`.) The result is a good Borel colouring `c` with values in `{1, ..., C*}` that is `(T - Rk)`-invariant.

**Step 3. A net.** Let `M_0` be empty and, for `j = 1, ..., C*`,

    M_j = M_(j-1) ∪ {x : c(x) = j, and wx ∉ M_(j-1) for all |w| <= k}.

Let `M` be the last of these sets. By (0) and induction `M_j` is `(T - Rk - jk)`-invariant. By assumption `log* h(n)/n` comes arbitrarily close to 0, and `h(2T) = |H_T|`. So we can choose `T` with

    T - Rk - C*k >= 3k.

(If the small values of `log* h(n)/n` occur at odd `n`, use `h(n-1) <= h(n)`.) Hence `M` is `3k`-invariant. It has two properties.

**(N1)** *For every `x` there is a `w` with `|w| <= k` and `wx ∈ M`.* Let `c(x) = j`. Either `x ∈ M_j`, or some `wx` is in `M_(j-1)`.

**(N2)** *If `x` and `wx` are in `M` and `|w| <= k`, then `wx ≈ x`.* Let `x` be in `M_i` but not in `M_(i-1)`, and `wx` in `M_j` but not in `M_(j-1)`. If `i < j`, then `x = w^(-1)(wx)` is in `M_(j-1)`, so `wx` could not enter at stage `j`. In the same way `j < i` is impossible. So `i = j`, and `c(x) = c(wx)`. Since `c` is good, `wx ≈ x`.

**Step 4. The clusters.** Fix an order on `B(k)`. For `x ∈ X` let `w_x` be the first `w ∈ B(k)` with `wx ∈ M`. Let `x F y` if `H_T w_x x = H_T w_y y`. This is a Borel equivalence relation.

*Bounded classes.* If `x F y`, then `y = w_y^(-1) g w_x x` with `g ∈ H_T`. So the distance of `x` and `y` is at most `2k + max{|g| : g ∈ H_T}`.

*Few classes in a ball.* Let `y = γx` with `|γ| <= r <= k`. The class of `y` is given by the orbit `H_T vx`, where `v = w_y γ`, `|v| <= 2k` and `vx ∈ M`. So let `v_1, ..., v_p ∈ B(2k)` be elements with `v_i x ∈ M` for all `i` and `v_i x ≈ v_j x` for no `i ≠ j`. We claim that the images in `Q` of the sets `B(k/2) v_1, ..., B(k/2) v_p` are pairwise disjoint. They are subsets of `B_Q(5k/2)` with `|B_Q(k/2)|` elements each. So the claim and (1) give `p <= D`.

Suppose that `w v_i` and `w' v_j` have the same image in `Q`, with `|w|, |w'| <= k/2` and `i ≠ j`. Then `v_i = g u v_j` with `u = w^(-1)w'` and `g ∈ N`. We have `|u| <= k` and `|g| <= 2k + k + 2k = 5k`. So `g ∈ H_(3k)`. Since `M` is `3k`-invariant, `u v_j x = g^(-1) v_i x` is in `M`. Now `v_j x` and `u(v_j x)` are both in `M`, so `u v_j x ≈ v_j x` by (N2). And `g ∈ H_(3k) ⊂ H_T` gives `v_i x ≈ u v_j x`. Hence `v_i x ≈ v_j x`, a contradiction.

So the Borel asymptotic dimension is at most `D - 1`. A locally finite Borel graph of finite Borel asymptotic dimension has a hyperfinite connectedness relation (Theorem 1.7 of arXiv:2009.06721, numbered as it is cited in arXiv:2608.18439). ∎

## Proof of Theorem 2

Let `Γ` be the union of finitely generated groups `Γ_1 ⊂ Γ_2 ⊂ ...` as in Theorem 1, with finite generating sets `S_1 ⊂ S_2 ⊂ ...`. The graphs that belong to `S_1, S_2, ...` have finite Borel asymptotic dimension. By the union theorem in arXiv:2009.06721 (Theorem 1.10, numbered as it is cited in arXiv:2608.18439) the union of their connectedness relations is hyperfinite. This union is the orbit equivalence relation of `Γ`.

It remains to find the groups `Γ_j` for the four classes. A finitely generated virtually nilpotent group has polynomial growth (J. Wolf). The conditions of Theorem 1 have to be checked for `h`.

*Class 1.* Write `L` as the union of finite groups `L_j`, `Y` as the union of finite sets `Y_j` and `Q` as the union of finitely generated groups `Q_j`, all increasing. Let `Γ_j` be generated by `Q_j` and the functions from `Y_j` to `L_j`. Its elements of length at most `n` have the form `(f, q)`, where `q` has length at most `n` in `Q_j` and `f` takes values in `L_j` and is 1 outside `B_(Q_j)(n) Y_j`. These `f` lie in a finite group, so `h(n) <= |L_j|^(|Y_j| |B_(Q_j)(n)|)`. So `log* h(n) <= log* n + ` a constant.

*Class 2.* The same with `FSym(Y_j)` in place of the functions from `Y_j` to `L_j`. Here `h(n) <= (|Y_j| |B_(Q_j)(n)|)!`.

*Classes 3 and 4.* Let `Γ_1 ⊂ Γ_2 ⊂ ...` be any finitely generated subgroups with union `Γ`, and `N_j = N ∩ Γ_j`. Then `Γ_j/N_j` is a finitely generated subgroup of `Γ/N`, so it is virtually nilpotent and hence finitely presented. The group `N_j` is locally finite, because it is soluble and torsion. The group generated by `N_j ∩ B(n)` has at most `m = |B(n)| <= |S_j|^n` generators.

- If `N` is abelian, then `N_j` is the normal closure of finitely many elements, since `Γ_j` is finitely generated and `Γ_j/N_j` is finitely presented. They have finite order and `N_j` is abelian, so `N_j` has a finite exponent `e`. So `h(n) <= e^m`.
- Let `N` be soluble of derived length `s` and exponent `e`. A soluble group of derived length `s` and exponent `e` with `m` generators has at most `β(m, s)` elements, where `β(m, 1) = e^m` and `β(m, s) = e^m β(m e^m + 1, s - 1)`. This follows by induction, since by Schreier's formula the commutator subgroup has at most `m e^m + 1` generators.

In both cases `h(n)` is at most a tower of exponentials in `n` of a fixed height, so `log* h(n) <= log* n + ` a constant. ∎

## Another proof for `Z/2 wr Z`, by commuting maps

Suppose that `Γ/N` is abelian, that `N` is the union of finite groups `1 = N_0 ⊂ N_1 ⊂ ...` with bounded index of `N_n` in `N_(n+1)`, and that `Γ` is generated by `N` and `t_1, ..., t_d` with `t_i N_n t_i^(-1) ⊂ N_(n+1)` and `[t_i, t_j] ∈ N_2`. On the disjoint union `W` of the spaces `X/N_n`, `n = 0, 1, ...`, let

    u(N_n x) = N_(n+1) x,      f_i(N_n x) = N_(n+1) t_i x.

These maps are well defined, they commute, and they are bounded-to-one. The relation that they generate on `W`, restricted to `X = X/N_0`, is the orbit equivalence relation of `Γ`. To see this, write `y = γx` as `t^b y = g t^a x` with products `t^a, t^b` of the `t_i` with exponents at least 0 and `g ∈ N`; then `N_m t^b y = N_m t^a x` for large `m`. By F. Shinko, F. Weilacher and J. Yu (arXiv:2608.18439) commuting bounded-to-one Borel maps generate a hyperfinite relation. By J. Wang, J. Yu and J. Zhu (arXiv:2609.26954) the asymptotic dimension of `d + 1` such maps is at most `d + 1`. If `Γ` is finitely generated, the distances in `X` and in `W` bound each other: a generator of `Γ` moves a point of `X` by a bounded distance in `W`, and two points of `X` at distance at most `r` in `W` differ by one of the finitely many elements `t^(-b) g t^a` with `g ∈ N_r` and exponents at most `r`. So all Borel actions of these groups have Borel asymptotic dimension at most `d + 1`, a better number than in Theorem 1. The condition on the index holds for `F wr Z` with `F` finite, and for `F_p[x, 1/x, 1/(1+x)] ⋊ Z^2`, where the two generators of `Z^2` multiply by `x` and by `1+x`. It fails for `Z/2 wr Z^2`.

## Attempts

**A single graph cannot decide hyperfiniteness.** We hoped to reduce Weiss's question to a question about one colouring: *does every locally finite Borel graph inside the relation have a Borel colouring with finitely many colours whose one-coloured connected pieces are finite?* If all these graphs have such a colouring, the relation is hyperfinite. But this condition is much too strong.

*A countable Borel equivalence relation `E` on `X` has this property for all locally finite Borel graphs `G ⊂ E` if and only if it is smooth, that is, has a Borel set that meets each class in exactly one point.*

*Proof.* Let `E` be smooth and `G ⊂ E` locally finite. The connectedness relation of `G` is smooth too. Choose a point in each connected piece in a Borel way, and colour the other points by the parity of their distance from it. A one-coloured connected set lies in one sphere, which is finite. Now let `E` be not smooth. On the space of infinite sets of natural numbers join `A` with `A` without its least element. This graph is locally finite, and its connected pieces are the classes of "equal up to finitely many elements", a hyperfinite relation. By the theorem of Galvin and Prikry, for every Borel colouring with finitely many colours there is an infinite set all of whose infinite subsets have the same colour. So there is an infinite one-coloured path. By the theorem of Harrington, Kechris and Louveau there is an injective Borel map to `X` that carries this relation into `E`. The image of the graph is a locally finite Borel graph in `E` without a colouring of the kind we want. ∎

The graph on infinite sets is an example in arXiv:2009.06721 (there for infinite Borel asymptotic dimension). So any proof for amenable groups has to use graphs with uniform bounds, as Theorem 1 does.

**Where the proof stops.** For `Z wr Z` the subgroup `N` is a free abelian group of infinite rank. There is no finite `H_T`, and Step 1 has no finite number of colours. With boxes in place of subgroups the invariance in (0) holds only outside a small set of points, and we do not see how to control these points everywhere. If `Q` has exponential growth, (1) fails; then the clusters have to be built in another way.

**Fast growth.** We do not know whether the condition `liminf log* h(n)/n = 0` is needed.
