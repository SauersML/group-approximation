---
rg: 2
id: wreath-products-over-infinite-groups-are-prime-proof
kind: route
title: With more counters than people two counters run for the same person, and two regions that cross in a bounded set give the place; for wreath products take counters at lamps that are far from each other
target: wreath-products-over-infinite-groups-are-prime
requires:
  - holes-with-addresses-make-a-group-prime
  - finitely-presented-factors-do-not-hide-lamplighters
artifacts: []
---
Notation, (Cone), (Prism), (Push), Lemma 1, Lemma 2 and Lemma 3 are those of `holes-with-addresses-make-a-group-prime-proof`. For `g in G` let `λ_(i,g)(w) = λ_i(g^-1 w)`. The metric is invariant from the left, so `λ_(i,g)` is an address in `gS_i`.

## Step 1. Two counters give the place

**(Reading)** Let `s`, `S_i`, `λ_i`, `z_i` for `i = 1,...,n` be as in the definition, and let `L` be given with `L s_0 + L <= s`. *There is a `D` with this property. Let `v: G -> G` be coarsely Lipschitz with constant `L`, let `g in G`, and let `λ_(i,g)(v_*(g z_i)) != 0` for two different `i`. Then `d(v(g),g) <= D`.*

*Proof.* Let `V_i` be the finite set of vertices of `z_i`. The vertices of `g^-1 v_*(g z_i)` lie in `g^-1 v(g V_i)`, a set of diameter at most `r = L diam V_i + L`. As `λ_i` is an address in `S_i` and is not 0 on this cycle, there is an `a in V_i` with `g^-1 v(ga) in N_(D')(S_i)`, where `D'` depends only on `r` and `λ_i`. As `d(v(g),v(ga)) <= L|a| + L`, we have `g^-1 v(g) in N_(D'')(S_i)` with a `D''` that does not depend on `v` or `g`. This holds for two different `i`. The intersection of the two neighbourhoods is bounded, so `|g^-1 v(g)|` is bounded by a constant. ∎

## Step 2. The lemmas of the first page

**Lemma 2 holds for `G`.** Let `X_1,...,X_m`, `u_l`, `F`, `L` be as in Lemma 2, and `v_(l,p)(x) = F(p with u_l(x) at the place l)`. The claim in its proof uses only type `FP_k`: there is an `s`, which depends only on `G`, `L`, `m`, such that `y ~ Σ_l (v_(l,p^l))_* y` at scale `s` for all `k`-cycles `y` of `T_(s_0)(G)` and all `p^1,...,p^m`. We may take `s` so large that (Reading) applies to all maps `v_(l,p)`; they have a common constant. Take `n = m + 1` and `S_i`, `λ_i`, `z_i` for this `s` and `n`. Let `g in G`. For each `i` the claim for `y = g z_i` gives

    0 != λ_i(z_i) = λ_(i,g)(g z_i) = Σ_l λ_(i,g)((v_(l,p^l))_*(g z_i)).

The summand `l` does not depend on `p^l`, because the other summands do not contain `p^l` and the sum is constant. So there is an `l(i)` for which it is not 0, whatever `p^(l(i))` is. There are `m + 1` numbers `i` and only `m` places, so `l(i) = l(j) = l` for some `i != j`. By (Reading) `d(v_(l,p)(g),g) <= D` for all `p`. This is the statement of Lemma 2. ∎

**Lemma 3 holds for `G`.** Take `n = 2` and an `s` as in the proof of Lemma 3. For `i = 1, 2` and all `p` we have `g z_i ~ (v_p)_*(g z_i)` at scale `s`, so `λ_(i,g)((v_p)_*(g z_i)) = λ_i(z_i) != 0`. By (Reading) `d(v_p(g),g) <= D`. ∎

**Quasi-isometries.** Let `f: G -> G'` and `f': G' -> G` be quasi-inverse to each other, and take `s_1`, `s'` as on the first page. If `S_i`, `λ_i`, `z_i` belong to `s'` and `n` in `G`, then `f(S_i)`, `λ_i f'_*`, `f_* z_i` are as needed for `G'` at scale `s`. If a cycle `w` of bounded diameter is far from `f(S_i)`, then `f'_*w` is a cycle of bounded diameter far from `S_i`. If a point is close to `f(S_i)` and to `f(S_j)`, its image under `f'` is close to `S_i` and to `S_j`, so it lies in a bounded set. ∎

`G` is infinite, because in a finite group every cycle of positive degree is a boundary at the scale of the diameter.

**Part 1 of the theorem.** The proofs of parts 1 to 5 on the first page use only Lemma 2 and that `G` is infinite. The same is true for steps 1 to 4 and for "Proof without a condition" on the second page. The section "Finitely presented groups have no such retracts" there shows that all `k`-cycles of `T_(s_0)(G)` are boundaries at one scale; this contradicts `λ_1(z_1) != 0` as well. ∎

## Step 3. Wreath products

Let `G = A wr Q` with `A != 1` and `Q` finitely generated and `Q` infinite. An element is a pair `(f,q)`: the lamplighter stands at `q in Q`, and `f: Q -> A` is 1 except at finitely many places. A step either moves the lamplighter by a generator of `Q`, or it multiplies the lamp at the place where the lamplighter stands by a generator of `A`. Here `k = 1`, `R = Z`, `s_0 = 1`. Let `a != 1` be one of the generators of `A`.

Let `s >= 1` and `n` be given, and `t = 3s`. As `Q` is infinite, there are `h_1,...,h_n in Q` with `|h_i| > t` and `d(h_i,h_j) > 2t` for `i != j`. Let `U_i` be the ball of radius `t` around `h_i` in `Q`. So the sets `{1}, U_1,...,U_n` are disjoint. Let

    S_i = { (f,h_i) : f(1) = a, and f(u) = 1 for all u outside {1} and U_i }.

The lamps in `U_i` are arbitrary. If `A` is infinite, `S_i` is not bounded.

*The counter.* Let `ω_i` be 0 on all edges of the Cayley graph except on those between two points of `S_i` that change the lamp at `h_i`, from `α` to `α'`. On such an edge let `ω_i = [α' = 1] - [α = 1]`, where `[...]` is 1 if the statement is true and 0 otherwise.

*`ω_i` is 0 on every closed walk of length at most `t`.* If the lamplighter does not come to `h_i`, this is clear. If it does, it stays in `U_i`, so the lamps outside `U_i` do not change. If they are not as in `S_i`, `ω_i` is 0 on every edge. If they are, `ω_i` adds up the changes of the number `[lamp at h_i shows 1]` along the walk, since this lamp changes only when the lamplighter stands at `h_i`. For a closed walk the sum is 0.

As on the first page `ω_i` gives a homomorphism `λ_i` on `H_1(T_s(G);Z)`: replace each pair `(x,y)` with `d(x,y) <= s` by a shortest walk.

*`λ_i` is an address in `S_i`.* The shortest walks stay within distance `s` of the vertices of the cycle. If these lie outside `N_s(S_i)`, no edge with `ω_i != 0` occurs.

*`λ_i` is not 0 on a closed walk `z_i` with steps of length 1:* start at `(1,1)`; change the lamp at 1 to `a`; go to `h_i`; change the lamp there to `a`; go back; change the lamp at 1 to 1; go to `h_i`; change the lamp there to 1; go back. The first change at `h_i` counts `-1`. The second counts 0, because the lamp at 1 shows 1. So `λ_i(z_i) = -1`.

*Two regions cross in a bounded set.* Let `i != j`, and let `x = (f,q)` lie in `N_D(S_i)` and in `N_D(S_j)`. There is a walk of length at most `D` from a point `(f_i,h_i)` of `S_i` to `x`. On this walk the lamplighter stays within distance `D` of `h_i`, and there are at most `D` changes of lamps. So

- `d(q,h_i) <= D`;
- `f(u) = f_i(u)` if `d(u,h_i) > D`; so `f(u) = 1` for all `u` outside the finite set `{1} ∪ U_i ∪ B(h_i,D)`;
- the distance of `f(u)` and `f_i(u)` in `A` is at most `D` for every `u`; so `|f(u)| <= D` for all `u` outside `{1} ∪ U_i`, and `|f(1)| <= D + 1`.

The last line for `j` in place of `i` gives `|f(u)| <= D` for all `u` outside `{1} ∪ U_j`, in particular for `u in U_i`. So `|f(u)| <= D + 1` for all `u`, and `f(u) = 1` outside a fixed finite set. As balls in `A` and in `Q` are finite, there are only finitely many such `x`. ∎

## Step 4. The question of Dumoncel

Let `d >= k >= 1` and `n >= 1`. In `Z^n wr_(Z^k) Z^d` the group `Z^d = Z^(d-k) x Z^k` permutes the lamps by its action on `Z^k`, in which `Z^(d-k)` does nothing. So the group is `Z^(d-k) x (Z^n wr Z^k)`.

*If `d = d'` and `k = k'`, the groups are quasi-isometric.* Let `H` be a subgroup of index `n` in `Z^k`. The subgroup of `Z wr Z^k` of all `(f,q)` with `q in H` has index `n`, and it is `Z^n wr H`, because the lamps on the `n` cosets of `H` can be put together. As `H` is isomorphic to `Z^k`, `Z^n wr Z^k` is quasi-isometric to `Z wr Z^k` for every `n`.

*If the groups are quasi-isometric, then `d = d'` and `k = k'`.* By the theorem on the second page, with `X = Z^(d-k)` and `Y = Z^(d'-k')`, these two groups are quasi-isometric, so `d - k = d' - k'` by growth; and `Z^n wr Z^k` and `Z^n' wr Z^k'` are quasi-isometric. So `k = k'` by Corollary I of V. Dumoncel ([arXiv:2502.01849](https://arxiv.org/abs/2502.01849)). The proof there uses Erschler's theorem: the Følner function of `Z^n wr Z^k` is `N^(N^k)` up to constants (`N -> C N`), and this is invariant under quasi-isometries. ∎

*Virtually abelian groups.* The theorem on the second page and Corollary I give the classification on the page of the claim: the first removes `X` and `Y` and matches the factors, the second compares two single factors. ∎

## Used without proof

In steps 1 to 3 nothing beyond the two pages named above. In step 4 Corollary I of arXiv:2502.01849 (we read the statement and its proof there). It rests on the theorem of A. Erschler on the Følner functions of wreath products (*On isoperimetric profiles of finitely generated groups*, Geom. Dedicata 100, 2003, Theorem 1); we have not seen that paper itself.
