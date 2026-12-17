---
rg: 2
id: lamps-on-a-group-and-on-its-quotient-proof
kind: route
title: "Leaves that differ in a lamp on H/N meet along a coset of N, leaves that differ in a lamp on H do not. Then switch a lamp here and a lamp far away: the four changes must cancel, so the place of a lamp does not depend on the state of the others"
target: lamps-on-a-group-and-on-its-quotient
requires:
  - lamps-on-several-quotients-embedding-theorem
artifacts: []
---
Notation is that of `lamps-on-several-quotients-embedding-theorem`, with `N_1 = 1`, `A_1 = A`, `N_2 = N`, `A_2 = B`; (0.1) and (0.2) are from its proof. A state is a pair `c = (c_1,c_2)`, where `c_1` is a state of the lamps on `H` (the *small* lamps) and `c_2` a state of the lamps on `H/N` (the *large* lamps). The two parts commute. As `N` is normal, any two cosets of `N` have finite Hausdorff distance, and `d_H(h,[q]) = d_(H/N)(hN,q)` for `q in H/N`. "Close" and "bounded" mean: with constants that do not depend on the points and states in question.

**Aptolic maps.** For a group `X` and finite groups `F`, `F'` a map `(c,x) -> (α(c),β(x))` from `F wr X` to `F' wr X'` is called an aptolic quasi-isometry if it is a quasi-isometry with a quasi-inverse of the same form. We quote from Genevois and Tessera, arXiv:2105.04878. They have cyclic lamps; a bijection `F -> Z_(|F|)` gives a quasi-isometry, so this is no restriction.

- *Proposition 3.1.* The map is an aptolic quasi-isometry if and only if `α` is a bijection, `β` is a quasi-isometry, and the Hausdorff distance between `β(supp c^(-1)c')` and `supp α(c)^(-1)α(c')` is bounded.
- *Proposition 3.3.* Then `|F|` and `|F'|` have the same prime divisors.
- *Theorem 3.8.* If moreover `X` is amenable, then `|F| = k^r`, `|F'| = k^s`, and `β` is quasi-`(s/r)`-to-one.
- *Proposition 3.11, with its proof.* If `|F| = k^r`, `|F'| = k^s` and `β` is a quasi-`(s/r)`-to-one quasi-isometry, then there is an aptolic quasi-isometry `(α,β')` with `β'` at bounded distance from `β`.
- *Proposition 3.12, with its proof.* If `X` is not amenable and `|F|`, `|F'|` have the same prime divisors, then there is an aptolic quasi-isometry `(α,id)` from `F wr X` to `F' wr X`.

## 1. Two kinds of pairs of leaves

Let `f: Γ -> Γ'` be a quasi-isometry. As in section 2 of `lamps-on-closed-geodesics-remember-the-manifold-proof`, or at the end of section 4 of the proof of the embedding theorem, there are a bijection `α` of the states and quasi-isometries `β_c: H -> H'` with common constants, such that `f(c,h)` is close to `(α(c),β_c(h))`; and the same for a quasi-inverse, with `α^(-1)` and quasi-inverses of the `β_c`.

**(1.1)** *If `(c,h)` is close to `(c',h)`, then `β_c(h)` is close to `β_(c')(h)`, and every lamp of `Γ'` in the support of `α(c)^(-1)α(c')` is close to `β_c(h)`.* This follows from (0.2). ("Close" for a lamp `μ` means that `[μ]` is close.)

*The states `c` and `c'` have the same small part if and only if `α(c)` and `α(c')` have.* Let `c != c'`. If they have the same small part, then by (0.1), for a fixed pair, all points `(c,h)` with `h in N` are at bounded distance from `c'H`, because all cosets of `N` in question have finite Hausdorff distance from `N`. As `N` is infinite, this set is unbounded. If a small lamp `x` is in the support of `c^(-1)c'`, then by (0.2) for every `D` the set of all points of `cH` at distance at most `D` from `c'H` is bounded. So the small parts are equal if and only if for some `D` this set is unbounded. A quasi-isometry that maps leaves near leaves preserves this.

So `α` induces a bijection `α_1` between the small parts of the states: the small part of `α(c)` is `α_1(c_1)`.

## 2. The place does not depend on the state

**Lemma.** *`d(β_c(h),β_(c')(h))` is bounded, for all states `c, c'` and all `h in H`.*

*Proof.* Fix `1 != a in A`, and for `h in H` let `a_h` be the state with `a` at the small lamp `h`. For a state `c` let `M_c(h)` be the support of `α_1(c_1)^(-1)α_1(c_1a_h)`, a finite set of small lamps, that is, of elements of `H'`. It is not empty, as `α_1` is injective. By (1.1) there is a `K` such that `M_c(h)` lies in the `K`-ball around `β_c(h)`, and also in the `K`-ball around `β_(ca_h)(h)`. So:

(2.1) *if `M_c(h) = M_(c')(h)`, then `d(β_c(h),β_(c')(h)) <= 2K`.*

*Large lamps.* If `c` and `c'` have the same small part, then `M_c(h) = M_(c')(h)` by definition.

*A small lamp far away.* Let `v` be a state that is nontrivial only at the small lamp `x`. Write

    α_1(ca_h) = α_1(c)δ_1,   α_1(cv) = α_1(c)δ_3,   α_1(cva_h) = α_1(cv)δ_2 = α_1(ca_h)δ_4,

where `α_1(c)` means `α_1(c_1)`. This is possible if `x != h`, because then `v` and `a_h` commute. So `δ_1δ_4 = δ_3δ_2`. We may assume that (1.1) holds with the same `K` for changes at `x`. The support of

- `δ_1` is in the `K`-balls around `β_c(h)` and `β_(ca_h)(h)`,
- `δ_2` is in the `K`-balls around `β_(cv)(h)` and `β_(cva_h)(h)`,
- `δ_3` is in the `K`-balls around `β_c(x)` and `β_(cv)(x)`,
- `δ_4` is in the `K`-balls around `β_(ca_h)(x)` and `β_(cva_h)(x)`.

There is an `R_0` such that `d(β_(c'')(h),β_(c'')(x)) > 2K` for all states `c''` if `d(h,x) >= R_0`. In this case the supports of `δ_1` and `δ_2` are both disjoint from those of `δ_3` and `δ_4`: compare `δ_1` with `δ_3` by `c'' = c`, `δ_1` with `δ_4` by `ca_h`, `δ_2` with `δ_3` by `cv`, and `δ_2` with `δ_4` by `cva_h`. At a lamp where `δ_1` or `δ_2` is not trivial, `δ_3` and `δ_4` are trivial, and so `δ_1` and `δ_2` agree there. Hence `δ_1 = δ_2`, and `M_c(h) = M_(cv)(h)`.

This is an equality of sets and not only of places up to an error. So we can change many small lamps one after the other: *if `c` and `c'` differ only at large lamps and at small lamps of distance at least `R_0` from `h`, then `M_c(h) = M_(c')(h)`.*

*A small lamp nearby.* If `v` is as before and `d(h,x) < R_0`, then `β_c(h)` is close to `β_c(x)`, this is close to `β_(cv)(x)` by (1.1), and this is close to `β_(cv)(h)`. There are at most `|B_H(R_0)|` small lamps of this kind. So we change first these and then all the others, and use (2.1). ∎

Let `β = β_1`. By the lemma `f(c,h)` is close to `(α(c),β(h))`, for all `c` and `h`.

## 3. From a quasi-isometry to (a) and (b)

*Small lamps.* Let the states `c` and `c'` differ only at the small lamp `x`. By (1.1), for `h = x`, and by the lemma the support of `α_1(c_1)^(-1)α_1(c'_1)` is in a ball of bounded radius `Q` around `β(x)`. If `c_1` and `c'_1` are arbitrary, change one lamp after the other: the support of `α_1(c_1)^(-1)α_1(c'_1)` is in the `Q`-neighbourhood of `β(supp c_1^(-1)c'_1)`. The same holds for `α_1^(-1)` and a quasi-inverse of `β`. So by Proposition 3.1 the map `(c_1,h) -> (α_1(c_1),β(h))` is an aptolic quasi-isometry `A wr H -> A' wr H'`. Proposition 3.3 and Theorem 3.8 give (a).

*Large lamps.* We can assume `α(1) = 1`: multiply `f` from the left by an element of `Γ'`. By section 1 `α` maps the states with trivial small part to such states. Let `α_2` be this bijection, from the states of the large lamps of `Γ` to those of `Γ'`. Let `c_2` and `c'_2` differ only at the large lamp `q`. For all `h in [q]` the points `(c_2,h)` and `(c'_2,h)` are close. By (1.1) and the lemma every `q'` in the support of `α_2(c_2)^(-1)α_2(c'_2)` is close to `β(h)`, for every `h in [q]`. There is such a `q'`. So `β([q])` lies in a bounded neighbourhood of `[q']`. Choose one such `q'` and call it `β̄(q)`. So `β̄(hN)` is close to `β(h)N'` in `H'/N'` for all `h in H`, and `β̄` is coarsely Lipschitz. The same holds for a quasi-inverse of `β`. So `β̄` is a quasi-isometry `H/N -> H'/N'`. Also the quasi-inverse maps `[q']` into a bounded neighbourhood of a coset of `N`, which must be close to `[q]`; so `β([q])` has bounded Hausdorff distance from `[β̄(q)]`. And the support of `α_2(c_2)^(-1)α_2(c'_2)` is in a bounded neighbourhood of `β̄(q)` in `H'/N'`. As before we get for arbitrary `c_2, c'_2`, and for the inverse maps, that `(c_2,q) -> (α_2(c_2),β̄(q))` is an aptolic quasi-isometry `B wr (H/N) -> B' wr (H'/N')`. Proposition 3.3 and Theorem 3.8 give (b).

## 4. From (a) and (b) to a quasi-isometry

Let `β` and `β̄` be as in the theorem. The assumptions on `β` and `β̄` pass to quasi-inverses, with the exponents interchanged.

**(4.1)** *There is an aptolic quasi-isometry `(α_1,β_1): A wr H -> A' wr H'` with `β_1` close to `β`.* If `H` is amenable, this is Proposition 3.11. If `H` is not amenable, then `β` has bounded distance from a bijection `β_1` (V. Nekrashevych 1998; K. Whyte, *Amenability, bilipschitz equivalence, and the von Neumann conjecture*, 1999). Compose the map of Proposition 3.12 from `A wr H` to `A' wr H` with the map `(c,h) -> (c∘β_1^(-1),β_1(h))` from `A' wr H` to `A' wr H'`.

In the same way there is an aptolic quasi-isometry `(α_2,β_2): B wr (H/N) -> B' wr (H'/N')` with `β_2` close to `β̄`. Let

    f(c_1,c_2,h) = (α_1(c_1),α_2(c_2),β(h)).

We show that neighbours in `Γ` are mapped to points at bounded distance. For `(c,h)` and `(c,hs)` this is clear. If the small lamp `h` is switched, then by Proposition 3.1 `α_1(c_1)` changes only at small lamps close to `β_1(h)`, and so close to `β(h)`; use (0.1). If the large lamp `hN` is switched, then `α_2(c_2)` changes only at large lamps that are close to `β_2(hN)` in `H'/N'`, and so close to `β(h)N'`. As `N'` is normal, these lamps `q'` satisfy: `d(β(h),[q'])` is bounded. Again use (0.1). The same holds for the map `(α_1^(-1),α_2^(-1),β^(-1))`, where `β^(-1)` is a quasi-inverse of `β`. The two maps are quasi-inverse to each other. So `f` is a quasi-isometry. ∎

## 5. The examples

*Where (W) holds.* This is part 2 of the embedding theorem, because the trivial group has dimension 0, and `asdim N` is at most the dimension of the manifold minus 2.

*Products of surface groups.* `H/N = π_1(S_2)` is not amenable. The identity of `H` is a map `β` as in the theorem.

*Free abelian groups.* Necessary: (a) and (b). Sufficient: let `n = k_1^r`, `m = k_1^s`, `p = l^u`, `q = l^v`. Choose real numbers `x, y > 0` with `y^(d-k) = u/v` and `x^k y^(d-k) = r/s`. Let `T` be the linear map that multiplies the first `k` coordinates by `x` and the others by `y`, and let `β(z)` be the point `T(z)` with all coordinates rounded down. It maps cosets of `N` near cosets of `N`. A finite set `S` in `Z^d` has `|det T|^(-1)|S|` preimages up to an error of at most a constant times `|∂S|`. So `β` is quasi-`κ`-to-one for `κ = 1/(x^k y^(d-k)) = s/r`, and `β̄` for `y^(-(d-k)) = v/u`.

*For `k = 0` and `d >= 2`* the group is `Z_(np) wr Z^d` up to a bijection of the lamp groups, and `Z^d` has quasi-`κ`-to-one quasi-isometries for all `κ > 0`. ∎
