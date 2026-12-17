---
rg: 2
id: almost-invariant-sets-on-a-line-are-rulers-proof
kind: route
title: "Count the points before t, compare the displacements inside a window, and add them up along a relator"
target: almost-invariant-sets-on-a-line-are-rulers
requires: []
---

The notation is that of the claim: `K`, `S`, `S^±`, the relators `r_1, ..., r_m` of length at most `ℓ`, and `κ` with (1). Put `x_s = 1` for one `s` with `e_s(r_j) ≠ 0` for some `j`, and `x = 0` otherwise: the right side of (1) is at most `κℓ`. So `κℓ >= 1`. Such words and `κ` exist: as `K` has no homomorphism onto `Z`, a vector `x` with `sum e_s(r) x_s = 0` for all relators `r` is 0; so finitely many vectors `(e_s(r_j))_s` span `R^S`.

Fixed numbers:

    θ = 1/(2κℓ + 2),      M = 5ℓ/4.

So `θ <= 1/4`, `M >= ℓ(1 + θ)`, and

    θ/(2M)  =  1/(5ℓ(κℓ + 1))  >=  1/(10 κ ℓ^2).                                         (2)

## 1. The ruler lemma

`Ω` is a totally ordered set on which `K` acts by order-preserving bijections, and `ν` is a measure on `Ω`. We consider two cases: `ν` is finite with countable support (all subsets are measurable), or `Ω = R` and `ν` is a locally finite Borel measure. In the first case let `N(t) = ν{x : x < t}`. In the second case let `N(t) = ν[0,t)` for `t >= 0` and `N(t) = -ν[t,0)` for `t < 0`. In both cases `N(t') - N(t) = ν[t, t')` for `t < t'`, where `[t, t') = {x : t <= x < t'}`. For `g` in `K` let

    τ_g(t) = N(gt) - N(t).

*Moving on.* For `t < t'` and `g` in `K`

    τ_g(t') - τ_g(t)  =  ν[gt, gt') - ν[t, t')  =  ( (g^-1)_*ν - ν )[t, t').              (3)

*Going back.* `τ_(g^-1)(t) = N(g^-1 t) - N(t) = -τ_g(g^-1 t)`.                             (4)

**Lemma.** *Let `t_0` be a point with `D = max over s in S^± of |τ_s(t_0)| > 0`. Let*

    J = { t in Ω : |N(t) - N(t_0)| <= MD },      J' = union of all [t, t') with t < t' in J.

*Then there is an `s` in `S^±` with `|s_*ν - ν|(J') > θD`. And `ν(J') <= 2MD`.*

*Proof.* `N` is nondecreasing, so `J` is convex, and so is `J'`. For `t < t'` in `J` we have `ν[t, t') = N(t') - N(t) <= 2MD`. Finitely many points of `J'` always lie in one such interval, and if `Ω = R`, then `J'` is the union of an increasing sequence of them. So `ν(J') <= 2MD`.

Suppose that `|s_*ν - ν|(J') <= θD` for all `s` in `S^±`. By (3), for `s` in `S^±` and `t` in `J`

    |τ_s(t) - τ_s(t_0)| <= θD.                                                            (5)

Let `r = s_n ... s_1` be one of the relators, `n <= ℓ`, and `t_i = s_i ... s_1 t_0`. Then all `t_i` lie in `J`, and even `|N(t_i) - N(t_0)| <= i(1+θ)D`: this is true for `i = 0`, and if it is true for `i - 1`, then `t_(i-1)` is in `J`, so `|N(t_i) - N(t_(i-1))| = |τ_(s_i)(t_(i-1))| <= D + θD` by (5). Since `t_n = t_0`,

    0  =  sum over i of τ_(s_i)(t_(i-1)),

and by (5) the sum of the `τ_(s_i)(t_0)` has absolute value at most `ℓθD`. If `s_i = s^-1` with `s` in `S`, then `τ_(s_i)(t_0) = -τ_s(s^-1 t_0)` by (4). The point `s^-1 t_0` is in `J`, because `|τ_(s^-1)(t_0)| <= D <= MD`. So by (5) `τ_(s_i)(t_0)` differs from `-τ_s(t_0)` by at most `θD`. Together

    | sum over s in S of e_s(r) τ_s(t_0) |  <=  2ℓθD      for every relator r = r_j.

By (1), `|τ_s(t_0)| <= 2κℓθD` for all `s` in `S`. For the inverses it follows by (4) and (5) that `|τ_(s^-1)(t_0)| <= 2κℓθD + θD`. So `D <= (2κℓ + 1)θD < D`, a contradiction. QED

By (2) the Lemma gives, for some `s` in `S^±`,

    |s_*ν - ν|(J')  >  θD  >=  (θ/2M) ν(J')  >=  ν(J') / (10 κ ℓ^2).                       (6)

**Remarks.** (a) *The displacement may vary.* Nothing is assumed about it outside `t_0`. If it varies by more than `θD` inside the window, this is just what the Lemma claims, by (3). (b) *The path of a relator stays in the window.* This is shown for all its beginnings, one after the other, and not assumed. (c) *Fixed points of `K` do no harm,* also if there are infinitely many of them near `t_0`. If the window contains a fixed point `t`, then `τ_s(t) = 0` for all `s`, and (5) fails for the `s` with `|τ_s(t_0)| = D`. (d) *Torsion in the abelianization* enters only through `κ`: a relator `s^k c`, where `c` has all exponent sums 0, gives `|τ_s(t_0)| <= 2ℓθD/k`.

**Which points have `D > 0`?** Let `t_0` be a point that is not fixed by `K`, such that `ν[t_0, t') > 0` for all `t' > t_0`. Some `s` in `S^±` moves `t_0`, and one of `s`, `s^-1` moves it to a larger point. So `τ_s(t_0) = ν[t_0, st_0) > 0` for this one, `D > 0`, `st_0` is in `J`, and `t_0` is in `J'`. In the first case all points with `ν{t_0} > 0` are of this kind, if they are not fixed. In the second case almost all points are: if `ν[t_0, t') = 0` for some `t' > t_0`, then `ν[t_0, q) = 0` for a rational number `q > t_0`; for each `q` the points `t_0 < q` with `ν[t_0, q) = 0` form an interval that is a countable union of intervals `[t_0, q)` of measure 0. This proves **Theorem 2**, since `ν(J') >= ν[t_0, st_0) > 0`. (`J'` is an interval, bounded or not.)

## 2. Many windows

**Covering.** *Finitely many convex sets have a subfamily with the same union in which each point lies in at most two members.* Take a subfamily with the same union and as few members as possible. If three members contain a point `x`, one of them reaches farthest to the left of `x` and one reaches farthest to the right (the parts of convex sets on one side of `x`, all containing `x`, are contained in each other). A third one is superfluous.

**Theorem 1 for measures.** Let `ν` be finite. Almost every point outside `Ω^K` lies in a set `J'` as in (6), by section 1. Given `ε > 0`, finitely many of these sets cover everything outside `Ω^K` up to measure `ε`. (It is enough to see that countably many of the sets have the same union. In the first case this is clear for the points of positive measure. In the second case countably many of the interiors have the same union as all interiors. A point `p` of the union that lies in no interior is an end point of some `J'`; for different left end points `p` of this kind the intervals have disjoint interiors, and the same holds for right end points. So there are only countably many such `p`, and one adds one interval for each.) Choose a subfamily `J'_1, ..., J'_k` as above, with elements `s_1, ..., s_k`. Then

    ν(Ω \ Ω^K) - ε  <=  sum over i of ν(J'_i)  <=  10κℓ^2 · sum over i of |(s_i)_*ν - ν|(J'_i)
                    <=  10κℓ^2 · 2 · sum over s in S^± of |s_*ν - ν|(Ω)  <=  40κℓ^2 · sum over s in S of |s_*ν - ν|(Ω),

since `|(s^-1)_*ν - ν|(Ω) = |s_*ν - ν|(Ω)`. Let `ε` go to 0. For the counting measure of `F` this is **Theorem 1**, because `|s_*ν - ν|(Ω) = |sF △ F|`.

**Functions.** Let `f` in `l^2(Ω)` be 0 on `Ω^K`, and let `ν` have the density `|f|^2`. Then `|s_*ν - ν|(Ω)` is the sum of `| |sf|^2 - |f|^2 |`, at most `|sf - f| · |(|sf| + |f|)| <= 2|f| |sf - f|` by the inequality of Cauchy and Schwarz. So `|f|^2 <= 80κℓ^2 |f| · sum |sf - f|`. ∎

## 3. The uses

**Use 1.** Said on the page. For the theorem of Antolín and Rivas: if the stabilizer `H` of a point `p` is co-amenable, there are finite sets in the orbit `Kp` with arbitrarily small `|sF △ F|/|F|` for all `s` in `S` (Følner's condition for actions). If `H ≠ K`, no point of this orbit is fixed by `K`. *The example.* The relators `a^2 b^-3`, `b^3 c^-7`, `a^-1 bc` (from `a^2 = abc`) have length at most 10 and the exponent vectors `u_1 = (2,-3,0)`, `u_2 = (0,3,-7)`, `u_3 = (-1,1,1)`. One checks `-10u_1 - 3u_2 - 21u_3 = (1,0,0)`, `-7u_1 - 2u_2 - 14u_3 = (0,1,0)`, `-3u_1 - u_2 - 6u_3 = (0,0,1)`. The largest sum of absolute values of the coefficients is 34. So `K` is perfect and `κ = 34`.

**Use 2.** We use the Lemma with `ν` the length and `N(t) = t`, only near a point. Let `a > 0` be so small that all generators and their inverses are defined on `[0, a)` and satisfy the inequality with `η` there, and also all beginnings of the words `r_j`, and that the `r_j` are the identity on `[0, a)`. Let `0 < t_0 < a/2`. A generator fixes 0, so `|s t_0 - t_0| <= η t_0` and `|s^-1 t_0 - t_0| <= η t_0/(1-η) <= 2η t_0`. So `D <= 2η t_0` and `MD <= (5ℓ/2) t_0/(10κℓ^2) <= t_0/4`, and the window `J` lies in `(0, a)`. We check (5) directly. Let `t` be in `J`.

- For a generator `s`: `|τ_s(t) - τ_s(t_0)| = |(st - st_0) - (t - t_0)| <= η |t - t_0| <= η MD`.
- For its inverse, by (4) and with `|s^-1 t - s^-1 t_0| <= |t - t_0|/(1-η)`: `|τ_(s^-1)(t) - τ_(s^-1)(t_0)| <= (η/(1-η)) MD`.

As `η <= 1/10`, both are at most `(10/9)(1/(10κℓ^2))(5ℓ/4) D = 5D/(36κℓ)`, and this is less than `D/(4κℓ) <= θD`. So (5) holds. If `D > 0`, the rest of the proof of the Lemma, which uses the action only at points of `J`, gives a contradiction. So `D = 0`: every generator fixes every `t_0 < a/2`, and `K = 1`.

*Class `C^1`.* If `K` maps onto `Z` there is nothing to show. If not, choose the words `r_j`. The derivatives of the generators are continuous and 1 at 0, so near 0 the inequality holds with every `η > 0`. So `K = 1`. *(If the derivatives at 0 are not all 1, they give a homomorphism from `K` to the positive real numbers, and `K` maps onto `Z`.)*

*Actions on all of `R` that preserve the orientation.* The same proof, without conditions on `t_0`. (The orientation is needed for the first of the two estimates: `(st - st_0) - (t - t_0)` is small only if `s` is increasing. The group of order 2 acts by `x -> -x` and changes no length.)

**Use 3.** Suppose that `K` acts on an ordered set `Ω` and moves a point `p`. Let `ν` be the image of the counting measure of `F` under the map `g -> gp`. Then `|s_*ν - ν|(Ω) <= |sF △ F|`, and no point of the orbit of `p` is fixed. So `|F| <= 40κℓ^2 · sum |sF △ F|` by Theorem 1. A left-orderable group acts on itself.

*The example `P`.* From the relations, `b` inverts `x = a^2` and `a` inverts `y = b^2` (by conjugation), so `x` and `y` commute. The element `ab` inverts `x` and `y`, so `z = (ab)^2` commutes with both. Next `a z a^-1 = z^-1`: this says `a^2 bab = b^-1 a^-1 b^-1`, that is `b a^2 b a b^2 = a^-1`; and `b a^2 b a b^2 = (b a^2 b^-1) b^2 a b^2 = a^-2 b^2 a b^2 = a^-1 (a^-1 b^2 a) b^2 = a^-1`. Then `b z b^-1 = baba = a^-1 z a = z^-1`. Finally

    ba = (ab)^-1 (ab)(ba) = (ab)^-1 a b^2 a = (ab)^-1 x y^-1 = z^-1 (ab) x y^-1 = x^-1 y z^-1 ab.

So `<x, y, z>` is normal, and `P` is the union of its cosets with `g = 1, a, b, ab`. That the elements `x^i y^j z^k g` are all different is well known: `P` acts on `R^3` as a crystal group in which `x, y, z` are independent translations and the four cosets have different linear parts.

*Multiplication by `a`.* `a x^i y^j z^k g = x^i y^-j z^-k ag`, and `a·1 = a`, `a·a = x`, `a·b = ab`, `a·ab = xb`. So two boxes are carried onto boxes of `F`, and two are shifted by 1 in the direction `x`. A cube with `q^3` points and its shift by one step differ in `2q^2` points. So `|aF △ F| = 4q^2`.

*Multiplication by `b`.* `b x^i y^j z^k g = x^-i y^j z^-k bg`, and `b·1 = b`, `b·b = y`, `b·a = x^-1 y z^-1 ab`, `b·ab = (ba)b = x^-1 y z^-1 a y = x^-1 z^-1 a`. The shifts are by 0, 1, 3 and 2 directions. So

    |bF △ F| = 2q^2 + 2(q^3 - (q-1)^3) + 2(q^3 - q(q-1)^2) = 12q^2 - 8q + 2.

**Use 4.** Let `K` be the fundamental group of `M`. It acts on the space of leaves `L = R` and preserves the orientation, as the foliation is co-oriented. As the foliation is taut, there is a closed transversal through each leaf; so no leaf in `M'` is fixed by all of `K`. Let `H = Stab(λ)`. The set `K/H` is an orbit in `L`, so by Theorem 1 we have `|φ| <= c · sum over s of |sφ - φ|` for `φ` in `l^2(K/H)`, where `c` does not depend on the foliation or on `λ`. It is well known that this gives a bound for the spectrum (R. Brooks 1981). Here is the argument, to see the constant. Let `P` be a compact fundamental domain for `K` in `M'`, with a boundary that is piecewise smooth. For each `s` in `S` choose a connected domain `U_s` that contains `P` and `sP`, compact and with a piecewise smooth boundary. Let `f` be a smooth function with compact support on `M'/H`, seen as a function on `M'` that is invariant under `H`. For a coset `kH` let `φ(kH)` be the norm of `f` in `L^2(k^-1 P)`. Then `|φ| = |f|`. The value of `sφ` at `kH` is `φ(s^-1 kH)`, the norm of `f` on `k^-1 sP`. Both `k^-1 P` and `k^-1 sP` lie in `k^-1 U_s`, and `P` and `sP` have the same volume. By the inequality of Poincaré there is a constant from which `f` differs on `k^-1 U_s` by at most `C` times the norm of `∇f` in `L^2(k^-1 U_s)`. So the two norms differ by at most `2C` times this number. Each point of `M'` lies in a bounded number of the sets `kU_s`. So `sum over s of |sφ - φ| <= C'|∇f|`, and `|f| <= cC'|∇f|`. The number `C'` depends only on `M`, `P`, `S` and the `U_s`.

**Use 5.** Let `n = |Ω|`, and `N(t)` the number of points before `t`. Let `A_s` and `B_s` be the domain and the image of `σ_s`, and let `δ_s` be the number of points outside `A_s` plus the number of points outside `B_s`. For `s^-1` take the inverse map. We call `t_0` *good* if all `σ_s^(±1)` are defined at `t_0` and all paths that belong to the words `r_j`, starting at `t_0`, are defined and return to `t_0`. As the maps are injective, at most `(mℓ + 2)·sum δ_s` points are not good because something is not defined, and at most `mδ` because a path does not return. So all but `C_1 δ` points are good.

Let `t_0` be good and not fixed by all `σ_s`. Let `D >= 1` be the maximum of `|N(σ t_0) - N(t_0)|` for `σ = σ_s^(±1)`. Let `J` be as before and `J^+ = {t : |N(t) - N(t_0)| <= (M+2)D}`. *Suppose that for all `s` the number of points of `J^+` outside `A_s` plus the number of points of `J^+` outside `B_s` is at most `θD`.* (A point outside both counts twice, as in `δ_s`.) Let `σ = σ_s^(±1)`, and let `t > t_0` be a point of `J` in the domain of `σ`. (For `t < t_0` exchange left and right.)

- *`σt` is in `J^+`.* It is not to the left, since `σt > σt_0`. Suppose `N(σt) > N(t_0) + (M+2)D`. Then the points `y` of `J^+` with `y >= σt_0` all lie in `[σt_0, σt)`. There are at least `(M+2)D - D` of them. All but `θD` are images under `σ`, of points in `[t_0, t)`. But this interval has at most `MD` points. As `M + 1 - θ > M`, this is a contradiction.
- *(5) holds for `t`.* The map `σ` carries the points of `[t_0, t)` at which it is defined onto the points of `[σt_0, σt)` that are images. So the numbers of points of the two intervals differ by at most the number of points of the first at which `σ` is not defined plus the number of points of the second that are not images, and this is at most `θD`.

The proof of the Lemma now applies word by word to the points `t_i`, since all paths from `t_0` are defined and return, and gives a contradiction. (For the use of (4) at an inverse letter: `s^-1 t_0` is in `J` and in the domain of `s`.) So for each such `t_0` there is an `s` such that more than `θD` points of `J^+`, counted in this way, are outside `A_s` or `B_s`. And `J^+` has at most `2(M+2)D + 1 <= (2M+5)D` points. Cover the good points that are not fixed by sets `J^+`, each point at most twice. So their number is at most `((2M+5)/θ) · 2 · sum δ_s`. ∎

**Use 6.** Let `A` be the mean of the operators `s` in `S^±` and 1 on `l^2(Ω)`, with `q` elements in all (counted with multiplicity). `A` is self-adjoint. For a unit vector `f` we have `sum over all of |sf - f|^2 = 2q - 2q <Af, f>`, so `<Af, f> = 1 - (1/2q) sum |sf - f|^2 <= 1 - c'` with a constant `c' > 0` by Theorem 1. And `<Af, f> >= -1 + 2/q`, because of the element 1. So the norm of `A` is at most some `ρ < 1`, and the chance to be back at `p` after `n` steps is `<A^n 1_p, 1_p> <= ρ^n`. ∎
