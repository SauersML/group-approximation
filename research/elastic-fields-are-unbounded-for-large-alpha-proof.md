---
rg: 2
id: elastic-fields-are-unbounded-for-large-alpha-proof
kind: route
title: "A held body with many small mouths and thin tubes makes the displacement at some point longer than far away; so for all large alpha elastic fields can be unbounded"
target: elastic-fields-are-unbounded-for-large-alpha
requires: [unbounded-elastic-fields-for-alpha-near-minus-one]
artifacts: []
---

## The theorem and the printed question

`Lu = -Δu - α∇div u` in `R^3`.

**Theorem.** *There is a number `α_1` such that for every `α >= α_1`:*
1. *There are a bounded domain `Ω` and a smooth `f` with compact support in `Ω` for which the solution `u` in `W_0^{1,2}(Ω)` of `Lu = f` is unbounded, although `u` is in `W_0^{1,q}(Ω)` for every `q < 3`. So in this one `Ω` the inequality `sup|u| <= C|Lu|_p^{1/2}|∇u|_q^{1/2}`, `p = q/(q-1)`, fails for every `q` in `(1,3)` and every constant `C`.*
2. *Nor is there, for any `q` in `(1,3)`, one constant `C` with which this inequality holds in all bounded open sets with smooth boundary.*

`Ω` is bounded and connected. It is a ball without infinitely many held bodies and one point. The bodies are disjoint, have smooth boundaries and shrink towards this point. The boundary of `Ω` is smooth except at this point, and only near it is `u` unbounded.

*Why `Ω` is connected.* The page named below puts smaller and smaller turned copies of one body `S'` round one point, where `S'` is a smooth body a little larger than the body `S` of the Proposition. That is one of the two bodies of Section 1; both are connected, with connected complement. (`U` is here the elastic field for the `α` in question, as on that page.) (i) Let `S'` be a compact neighbourhood of `S` with smooth boundary, close to `S`; keep only the component that contains `S`, and add the bounded parts of its complement. Then `S'` is connected with connected complement. Every point outside `S` can be joined with infinity by a path at a positive distance from `S`. So these bodies still shrink to `S`, the point `x` of the Proposition stays outside, and `U_{S'}(x)e -> U_S(x)e`. (ii) If two disjoint compact sets in `R^3` have connected complements, so has their union (Mayer-Vietoris). (iii) On that page `S_k` is the union of the copies placed up to step `k`. It lies outside the closed ball of radius `√ε_k` round the point, and all later copies lie inside this ball. By (ii) the complement of `S_k` and this ball together is connected, and so is its part in `B_4`, because all copies lie in `B_1`. `Ω` is the increasing union of these sets, so it is connected.

*Limits.* The proof gives no value for `α_1`. By `elastic-fields-are-bounded-in-arbitrary-domains`, `α_1` is larger than 27.63. Between 27.63 and `α_1` the question stays open.

*The printed question.* V. Maz'ya, *Seventy Five (Thousand) Unsolved Problems in Analysis and Partial Differential Equations*, Integral Equations Operator Theory 90 (2018), article 25, Section 5.21, p. 23, takes `α > -1`, `1 < q < 3`, `p = q/(q-1)`, and `L_0^{1,q}(Ω)`, the completion of `C_0^∞(Ω)` in the Sobolev space `L^{1,q}(Ω)`. It says that the condition `α ∈ (α_-, α_+) ≈ (-0.194, 1.524)` (5.16) implies the inequality `|u|_∞ <= C|Lu|_p^{1/2}|∇u|_q^{1/2}` (5.17), "where C is an absolute constant depending only on α". Then:

> Problem 42. Does (5.17) hold for an arbitrary domain Ω ⊂ R^3 without the assumption (5.16)?

*Why the theorem answers it for `α >= α_1`.* These `α` lie outside (5.16). The question allows every domain and asks for no smoothness, so the one bad point of the boundary is allowed. `u` is in `W_0^{1,q}(Ω)` for all `q` in question, `Lu` is smooth with compact support, so the right side of (5.17) is finite, and the left side is infinite. No constant helps, not even one that depends on `Ω`. If only smooth boundaries are admitted, part 2 still excludes a constant that depends on `α` and `q` only.

*Where the theorem comes from.* The page `unbounded-elastic-fields-for-alpha-near-minus-one` proves for every single `α > -1`: if one compact set, held fixed in infinite elastic space that is displaced by `e` at infinity, leads to `|u| > |e|` at one point, then 1 and 2 are true for this `α`. So one such set is enough. Sections 0 to 5 construct it.

## The reason

Hold a small ball of radius 1 fixed in nearly incompressible material that is displaced by a vector of length 1. In front of the ball the pressure is about 1. For a ball of radius `b` it is only `1/b`: small bodies make large pressure. Collect the pressure in front of `N` small balls through fine channels and lead it by tubes to one hole of radius `b = N^{1/3}`. The `N` channels together let as much through as this one hole. So a fixed share of the pressure 1 arrives at the hole, and pressure 1 at a hole of radius `b` moves the material in it by about `b`. That is more than 1.

The tubes hold the material back too, so the balls see less than the full displacement. The work is to show that this costs less than the factor `N^{1/3}`.

This is the idea. The proof is by contradiction and shows a little less: for every large `N`, either the body with closed channels already has a point outside it where the displacement is longer than 1, or the open body has one in its exit hole. It doesn't say which. The Theorem needs only one such point.

*Where to look for an error first:* Lemma 2, Lemma 3 and Lemma 4.

## 0. What has to be shown

`A(u,v) = ∫ Du:Dv`. Let `D` be the space of fields `w` in `R^3` with `div w = 0`, `Dw` in `L^2`, `w` in `L^6`. Let `S` be a compact set, the closure of an open set with piecewise smooth Lipschitz boundary, with connected complement. For `|e| = 1` let `U_S e = e - w`, where `w` minimises `A(w,w)` among the `w` in `D` with `w = e` on `S`. Let `X_S` be the space of the `φ` in `D` with `φ = 0` on `S`. Then `A(U_S e, φ) = 0` for `φ` in `X_S`, and outside `S` there is a pressure `p` with `-ΔU + ∇p = 0` and `p -> 0` at infinity. We call a field with divergence 0 and such a pressure a *solution*. This is the limit of elastic fields for incompressible material.

**Proposition.** *There are `S`, `e` and a point `x` outside `S` with `|U_S(x)e| > 1`.*

**The Proposition gives the Theorem.** `S` and `x` are fixed now. Let `w_α` minimise `∫|Dw|^2 + α(div w)^2` among the `w` with `Dw` in `L^2`, `w` in `L^6`, `w = e` on `S`; `e - w_α` is the elastic field for `α`. The field `w` above is a competitor, so `|Dw_α|_2^2 + α|div w_α|_2^2 <= A(w,w)`. A weak limit of `w_α` for `α -> ∞` has divergence 0, is `e` on `S` and has energy at most `A(w,w)`. So it is `w`, the energies converge, and the convergence is strong.

It is also pointwise outside `S`. Let `P_α = α div w_α`, `α >= 0`. The divergence of the equation is `(1+α)Δdiv w_α = 0`, so `P_α` is harmonic, and `∇P_α = -Δw_α`. In a ball `B` outside `S` the norm of `∇P_α` in `H^{-2}(B)` is at most `C|w_α|_{L^2(B)}`. As `∇P_α` is harmonic, it is bounded in a smaller ball, with all derivatives, by `C|w_α|_{L^2(B)}`. By `Δw_α = -∇P_α` the same holds for `w_α`. The constants don't depend on `α`. So `w_α(x) -> w(x)`, and there is `α_1` with `|e - w_α(x)| > 1` for all `α >= α_1`. By the page named above, the Theorem follows. ∎

To prove the Proposition we assume, for a contradiction, that for the two bodies `S_0` and `S` of Section 1, with `e` the direction of their axis and for all large `N`,

**(H)** `|U_{S_0}e| <= 1` and `|U_S e| <= 1` everywhere outside the body.

## 1. The body and the constants

*Order of the constants.* Each one may depend on those before it.
- `L >= 4`, `η_0`, `s_0`: absolute.
- `K >= 2`, from `η_0`.
- `η`, from `K` and `s_0`.
- `t'`, from `η` and `L` (Lemma 2).
- `L_0`, from `t'`, `η` and `s_0`.
- `t`, from all of these.
- `N`, last: all statements are for large `N`.

`C` is an absolute constant, `C_t` may depend on everything but `N`. The exact conditions are where they are used, and once more at the end. `t` doesn't depend on `N`, because the compactness arguments use only the bounds (4) in one ball `B_{L_0}`, in which `N` doesn't occur.

Let `c = N^{(K+2)/3}`, `z = cN^K = N^{(4K+2)/3}`, `b = N^{1/3}`, `R = Nz/(2π)`.

*The ring* is the solid torus of all points at distance at most `2c` from the *middle circle*, the circle of radius `R` round the axis `Re` in the plane `e·x = 0`. Let `y_1, …, y_N` be equally spaced points on the middle circle, at distance `z` along the circle.

*The spikes.* Spike `i` is a body of revolution round the line through `y_i` parallel to `e`. Its tip is at `x_i = y_i - ze`. Let `s` be the coordinate along this line with `s = 0` at `x_i` and `s = z` at `y_i`, and `ρ` the distance to the line. Let

`κ(s) = min(c, t·max(1,s))`.

The spike consists of the unit ball round `x_i` and of the tube `0 <= s <= z`, `ρ <= 2κ(s)`, without the open *channel* `ρ < κ(s)`, `s < z - 3c`. Here `t <= 1/4`. So the tube begins inside the ball and leaves it with a wall between the radii `t` and `2t`, and its outer radius is always twice the radius of the channel. From the tip the channel is first straight with radius `t` through the ball, then widens with slope `t` up to the radius `c`, then it is straight again. It is open at the front point `x_f = x_i - e` of the ball, the *mouth*, and closed at its *base* `s = z - 3c`.

`S_0` is the ring with the `N` spikes. It is connected, its complement is connected, and it is invariant under the rotation by `2π/N` about the axis `Re`.

*`S`* is `S_0` without the following open set: the tube of all points at distance less than `c` from the middle circle; the cylinders `ρ < c`, `z - 3c <= s <= z`, which join the channels to this tube; and one funnel. The funnel starts from the tube midway between two spikes, goes in the direction `+e` and narrows to the radius `b`, with which it reaches the surface of the ring. Let `E` be this *exit hole*, a piece of the surface of the ring with area at most `Cb^2`. `S` is connected, and so is its complement, through the mouths and the exit.

Let `u_0 = U_{S_0}e` with pressure `p_0`, `u = U_S e`, `v = u - u_0`. All are extended by 0 into their bodies. As `S ⊂ S_0`, `v` is in `X_S`. By symmetry `u_0` is invariant under the rotation by `2π/N`.

## 2. The channels are quiet

**Lemma 1.** *Let `u` be a field in a channel with divergence 0, `u = 0` on the wall and on the base, and `A(u,φ) = 0` for all fields `φ` with divergence 0 in `H^1` that vanish on the wall, on the base and outside a part of the channel. Let `Q(s)` be the energy of `u` in the part of the channel deeper than `s`. Then `Q(s + κ(s)) <= θQ(s)`, with `θ < 1` absolute.*

*Proof.* As the channel is closed at its base, the flux of `u` through each cross section is 0. Let `G` be the slab between `s` and `s + κ(s)`. Up to scaling these slabs have only a compact family of Lipschitz shapes. Let `ξ` depend on the depth only, 0 at the upper end of `G`, 1 at the lower end. As the flux is 0, `∫_G ∇ξ·u = 0`, and there is `b` in `H_0^1(G)` with `div b = ∇ξ·u` and `|Db|_2 <= C|∇ξ·u|_2 <= C|Du|_{L^2(G)}`. The field that is `u` below `G`, `ξu - b` in `G` and 0 above is a test field. So `Q(s+κ) <= C(Q(s) - Q(s+κ))`. ∎

The energy of `u_0` is at most `CNz`, by (5) below. Between `s = z/2` and `s = 3z/4` there are at least `N^K/8` slabs. So for large `N` the energy of `u_0` in each channel deeper than `3z/4` is at most `e^{-6N}`. Let `Z` be the slab `3z/4 < s < 3z/4 + c` and `P` the mean of `p_0` over `Z`. By `|p_0 - P|_{L^2(Z)} <= C|∇p_0|_{H^{-1}(Z)} <= C|Du_0|_{L^2(Z)}` there is a cross section `Σ` in `Z` with

`∫_Σ |Du_0|^2 + |p_0 - P|^2 <= c^{-1}e^{-5N}`.

By symmetry `P` and the place of `Σ` are the same for all spikes.

## 3. The balance: `P` is small

*An identity.* For `φ` in `X_S` let `q(φ)` be the sum of the fluxes through all channels, in the direction of the ring. It is also the flux out of the ring through `E`. Then

`A(v,φ) = Pq(φ) - ∫_E (p_0ν - ∂_νu_0)·φ + small`, `|small| <= e^{-N}A(φ,φ)^{1/2}`,    (1)

with `ν` the outer normal of the ring. For `A(u,φ) = 0`, so `A(v,φ) = -A(u_0,φ)`. In the ring `u_0 = 0`. The parts of the channels deeper than `Σ` contribute at most `e^{-2N}A(φ,φ)^{1/2}`. In what remains, `u_0` is a solution and `φ` vanishes on the boundary except on the sections `Σ` and on `E`. The outer normal of this region is `e` on `Σ` and `-ν` on `E`. So the sections give `∫_Σ(∂_eu_0 - p_0e)·φ`, which is `-P` times the flux up to a small term, as `|φ|_{L^2(Σ)} <= Cc^{1/2}|Dφ|_2`, and `E` gives `∫_E(p_0ν - ∂_νu_0)·φ`. This is (1).

*The traction on `E`.* On the side `+e` of the ring there are no spikes. Within the distance `c` of `E` the surface of `S_0` is smooth on the scale `c`, and `|u_0| <= 1` by (H). So `|Du_0| <= C/c` there, and `p_0` varies by at most `C/c`. Go from there in the direction `e` to infinity. At distance `s` from `E` the ball of radius `s/2` is free of `S_0`, so `|∇p_0| = |Δu_0| <= Cs^{-2}` by (H). The integral from `c` to infinity is `C/c`. As `p_0 -> 0` at infinity, `|p_0| + |Du_0| <= C/c` on `E`.

*An explicit field.* There is `g` in `X_S` with `q(g) = 1` and flux `1/N` through each mouth, with

`A(g,g) <= C_t/N`, `∫_E|g| <= C`.    (2)

A flux `q` through a tube of radius `r` and length `l` can be carried with energy `Cq^2l/r^4`, through a region of size `r` with energy `Cq^2/r^3`.
- *Channels:* the flux is `1/N`. The part through the ball needs `CN^{-2}t^{-4}`, the widening part `CN^{-2}∫(ts)^{-4}ds <= CN^{-2}t^{-4}`, the straight part `CN^{-2}z/c^4`. All `N` together: `C_t/N`, as `z/c^4 = N^{-2} <= 1`.
- *Ring:* the flux is at most 1 and the length `Nz`, so it needs `CNz/c^4 = C/N`. The places where the channels enter are included.
- *Funnel and exit:* `C/b^3 = C/N`.
- *Outside:* the flux comes to each mouth in the cone with half angle 45 degrees round `-e` from `x_f`, as a radial field `N^{-1}s^{-2}` times a profile, `s` the distance to `x_f`. It leaves the exit in such a cone round `+e`. Near the mouths and the exit these fields are joined to those inside, on the scale `t` or `b`. The cones don't meet `S`, because all mouths lie in one plane with `S` on one side of it, and the ring lies on one side of its tangent plane at `E`. The energy of one mouth is `C_tN^{-2}`, that of the exit `C/b^3`. Two mouths at distance `D`: where both cones overlap, both distances are at least `D/4` and comparable. So the mixed term is at most `CN^{-2}∫_{s>D/4}s^{-6}s^2ds <= CN^{-2}D^{-3}`. The sum over all pairs is at most `CN^{-1}z^{-3}`. The mixed terms with the exit are bounded by Schwarz' inequality.

*Below.* By (1) and (2), `A(v,g) >= P - C/c - e^{-N}`.

*Above.* On `E`, `u_0 = 0`, so `q(v) = ∫_E u·ν <= Cb^2` by (H), and `∫_E|v| <= Cb^2`. By (1), if `P >= 0`, `A(v,v) <= C(P + 1/c)b^2 + e^{-N}A(v,v)^{1/2}`.

If `P >= C'/c` with a suitable absolute `C'`, this gives `P/2 <= A(v,g)` and `A(v,v) <= CPb^2 + e^{-N}`. So `P^2/4 <= A(v,v)A(g,g) <= C_t(Pb^2 + e^{-N})/N`, and `P <= C_tb^2/N = C_tN^{-1/3}` for large `N`. If `P < C'/c`, this holds too, because `c >= N^{4/3}`. So in any case

`P <= C_tN^{-1/3}`.    (3)

Sections 4 and 5 show `P >= c_1N^{-1/6}` with an absolute `c_1 > 0`. For large `N` this contradicts (3).

## 4. What the tips see

*Start.* Let `ρ_e` be the distance to the axis `Re`, `e_φ` the unit vector of the angle about it, and `Ψ_e = (1/2)(ρ_e - R^2/ρ_e)e_φ`. Then `curl Ψ_e = e`, and `Ψ_e = 0` on the cylinder `ρ_e = R`. This cylinder contains the *skeleton*: the middle circle and the segments from `y_i` to `x_i`. Let `d` be a regularised distance to the skeleton. `S_0` lies in `d <= 3c`. Let `χ` be the logarithmic cut-off, 1 for `d <= 4c`, 0 for `d >= z/8`, `|∇χ| <= C/(d log(z/c))`, `|D^2χ| <= C/(d^2log(z/c))`. The field `curl(χΨ_e)` is in `D` and is `e` on `S_0`. As `|Ψ_e| <= Cd` where `χ` varies, its derivative is at most `C/(d log(z/c))`. The skeleton has length `2Nz`. So with `w = e - u_0`

`A(w,w) <= CNz/log(z/c) = CNz/(K log N)`.    (5)

In the neighbourhood `V` of width `2z` of the middle circle

`∫_V|w|^2 <= Cz^2 log N · A(w,w)`.

For by Hardy's inequality `∫|w|^2 <= CR^2A(w,w)` over the neighbourhood of width `R/2`. In each half plane that ends at the axis `Re` one compares the disc of radius `2z` with that of radius `R/2`: `∫_{2z}|w|^2 <= C(z/R)^2∫_{R/2}|w|^2 + Cz^2log(R/z)∫_{R/2}|Dw|^2`. Then one integrates along the circle.

The balls `B(x_i,z/4)` are disjoint and lie in `V`. By symmetry each has the same share, at most `Cz^3/K` of `∫|w|^2` and `Cz/(K log N)` of the energy.

*One spike.* In `B(x_i,z/4)` the set `S_0` consists of one spike only and is invariant under all rotations about its axis. Take `x_i` as the origin. Let `u_s` be the mean of `u_0` over these rotations, `p_s` that of `p_0`. We say *symmetric* for "invariant under the rotations about the axis of the spike". Let `B_r` be the ball of radius `r` round `x_i`, `μ(r)e` the mean of `u_s` over `B_r`, and

`D(r) = r^{-1}∫_{B_r}|Du_s|^2 +` the mean of `|u_s - μ(r)e|^2` over `B_r`.

Let `r_0` be the largest number `L^nL_0 <= z/4`, `n` an integer. The energy part of `D(r_0)` is at most `C/(K log N)`. As `r_0 >= z/(4L)` and `L` is absolute, for `K` large

`|μ(r_0) - 1| <= η_0`, `D(r_0)^{1/2} <= η_0`.

*Two properties of `u_s`.*

(a) `A(u_s,φ) = 0` for every symmetric `φ` in `H_0^1(B_r)`, `r <= z/4`, with divergence 0 and `φ = 0` on `S_0`. For such a `φ` is in `X_{S_0}`, and `A(u_s,φ) = A(u_0,φ)`.

(b) *The flux of `u_s` is 0 through every disc that is centred on the axis, perpendicular to it, and has its rim in `S_0`.* For the spike together with its channel contains with each point the disc with this rim. So such a disc meets the complement of `S_0` in a whole cross section of the channel or not at all. Behind the mouth the channel has a wall all round, and it is closed at its base.

*Potentials.* Let `u` in `H^1(B_1)` be symmetric with divergence 0, `u^φ` its component in the direction `e_φ` of the angle, `u^s` that along the axis. Let

`ψ(ρ,s) = ∫_0^ρ u^s(ρ',s)ρ'dρ'`, `Ψ = (ψ/ρ)e_φ`.

Then `u = curl Ψ + u^φe_φ`, and `2πψ` is the flux through the disc with rim `(ρ,s)`. `|Ψ|_2 <= C|u|_2` by the maximal inequality. `div Ψ = 0`, so `-ΔΨ = curl curl Ψ`, and `|Ψ|_{H^2(B_{7/8})} <= C|u|_{H^1(B_1)}`. Conversely, for symmetric `Ψ = Ψ^φe_φ` and a symmetric function `ζ`, `curl(ζΨ) = ζcurl Ψ + ∇ζ×Ψ` has divergence 0, and so has `ζu^φe_φ`.

**Lemma 2 (a thin set round the axis isn't seen).** *Let `T` be empty or a closed ball round 0 with radius at most 1/4. Let `t_j -> 0`, and let `F_j` be closed symmetric sets in `B_1` that differ from `T` only within `ρ <= t_j`. Let `u_j` be symmetric fields, bounded in `H^1(B_1)`, with divergence 0, `u_j = 0` on `F_j`, and with the properties (a) and (b) for `F_j` in place of `S_0`. Then a subsequence converges weakly in `H^1(B_1)` and strongly in `H^1(B_{1/2})` to a field `û` that vanishes on `T` and is a solution in `B_1` outside `T`, also across the axis.*

*Proof.* Let `û` be a weak limit. It is 0 on `T`, because `T` without `F_j` lies in `ρ <= t_j`. Let `χ_j(ρ)` be the logarithmic cut-off, 1 for `ρ <= t_j`, 0 for `ρ >= t_j^{1/2}`, `|∇χ_j| <= C/(ρ|log t_j|)`, `|D^2χ_j| <= C/(ρ^2|log t_j|)`. Then

`|∇χ_j|_2 -> 0` and `|ρD^2χ_j|_2 -> 0`.    (6)

*`û` is a solution.* It is enough to test with symmetric smooth `φ` with divergence 0 and compact support in `B_1` outside `T`. The potential `Ψ` of `φ` vanishes on `T`, since `T` contains with each point the disc with this rim, and near the sphere, since there the flux of `φ` through the whole section is 0. Also `|Ψ| + |φ^φ| <= Cρ`. So `φ_j = curl((1-χ_j)Ψ) + (1-χ_j)φ^φe_φ` vanishes on `F_j`, and by (6) it tends to `φ` in `H^1`. `A(u_j,φ_j) = 0` gives `A(û,φ) = 0`.

So by regularity at the smooth surface of `T`, in `B_{7/8}` outside `T` the fields `û`, `Dû` and the pressure `p̂` (with a suitable constant) are bounded. The potential `Ψ̂` of `û` is 0 on `T`, and `|Ψ̂| + |û^φ| <= C_ûρ`, `|DΨ̂| <= C_û` in `B_{7/8}`.

*Strong convergence.* Let `û_j = curl((1-χ_j)Ψ̂) + (1-χ_j)û^φe_φ`. It vanishes on `F_j`, and by (6) `û_j -> û` in `H^1(B_{7/8})`. Let `y_j = u_j - û_j`, `Ψ_j` the potential of `u_j`, `Y_j = Ψ_j - (1-χ_j)Ψ̂` that of `y_j`. Let `ζ(|x|)` be 1 on `B_{1/2}` and 0 outside `B_{3/4}`, and

`φ_j = curl(ζ^2Y_j) + ζ^2y_j^φe_φ = ζ^2y_j + ∇ζ^2×Y_j`.

`φ_j` has divergence 0. On `F_j` it is 0: there `y_j = 0`, and `Ψ_j = 0` by (b), so `Y_j = 0`. So `φ_j` is a test field for `u_j`, in the channel as well as outside, and `A(u_j,φ_j) = 0`.

`y_j -> 0` in `L^2(B_{7/8})`. `Ψ_j` is bounded in `H^2(B_{7/8})` and tends to `Ψ̂` in `L^2`, so it converges in `H^1(B_{3/4})`, and `Y_j -> 0` in `H^1(B_{3/4})`. The `φ_j` are bounded in `H^1`.

`A(û,φ_j) -> 0`. If `T` is empty, it is 0. If `T` is a ball, `φ_j` needn't vanish on the part of its surface with `ρ <= t_j`, where the channel ends. This part has area at most `Ct_j^2`. So, with the normal `ν` that points into `T`, `|A(û,φ_j)| = |∫_{∂T}(∂_νû - p̂ν)·φ_j| <= C_ût_j|φ_j|_{L^2(∂T)} -> 0`.

So `A(y_j,φ_j) = A(u_j - û,φ_j) + A(û - û_j,φ_j) -> 0`. On the other side

`A(y_j,φ_j) = ∫ζ^2|Dy_j|^2 + ∫Dy_j:(y_j⊗∇ζ^2 + D(∇ζ^2×Y_j))`,

and the second integral tends to 0. So `Dy_j -> 0` in `L^2(B_{1/2})`. ∎

**Corollary.** *For every `ε > 0` there is `t' > 0` with this property. For all `t`, `N` and `r <= z/4`: if `S_0 ∩ B_r` lies in `ρ <= t'r`, then*

`D(r/L) <= (C/L^2)D(r) + ε(μ(r)^2 + D(r))`, `|μ(r/L) - μ(r)|^2 <= C_LD(r) + ε(μ(r)^2 + D(r))`.

*Proof.* Otherwise there are counterexamples with `t'_j -> 0`. Scale `B_r` to `B_1` and normalise to `μ(1)^2 + D(1) = 1`. By (a), (b) and Lemma 2 with empty `T` they converge to a solution `û` in all of `B_1`, with `μ_j(1) -> μ̂(1)`, `D̂(1) <= liminf D_j(1)`, and `D_j(1/L)`, `μ_j(1/L)` converge to the values of `û`. As `û - μ̂(1)e` is a solution, `|Dû|^2 <= CD̂(1)` in `B_{1/2}`. So `D̂(1/L) <= (C/L^2)D̂(1)` and `|μ̂(1/L) - μ̂(1)|^2 <= C_LD̂(1)`. This is a contradiction. ∎

*Down to the tip.* Fix the absolute number `L >= 4` with `C/L^2 <= 1/16`. Take `ε = min(η^2,1/16)`, `t'` from the Corollary, `L_0 >= 1/t'` and `t <= t'/2`. In `B_r`, `r >= L_0`, the spike lies in `ρ <= max(1,2tr) <= t'r`. Let `r_k = L^{-k}r_0`, so `r_n = L_0`, and `x_k = D(r_k)^{1/2}/|μ(r_k)|`. By the Corollary, with an absolute `C_2 >= 1`,

`D(r_{k+1})^{1/2} <= D(r_k)^{1/2}/2 + η|μ(r_k)|`, `|μ(r_{k+1}) - μ(r_k)| <= C_2(x_k + η)|μ(r_k)|`.

Let `η_0 <= 1/2` and `η` be so small that `2η_0 + 7η <= 1/(3C_2)`. Then `x_0 <= 2η_0`, and by induction `C_2(x_k + η) <= 1/3` and

`x_{k+1} <= (3/2)(x_k/2 + η) = (3/4)x_k + (3/2)η`, so `x_k <= 2η_0(3/4)^k + 6η`.

`μ` keeps its sign, and in each step it loses at most the factor `1 - C_2(x_k + η)`. This factor is at least 2/3, and at least `exp(-2C_2(x_k + η))`. As `Σx_k <= 8η_0 + 6ηn` and `n <= log z <= 2K log N`,

`μ(L_0) >= (1/2)exp(-16C_2η_0 - 14C_2ηn) >= 2c_1N^{-28C_2ηK}`, `c_1 > 0` absolute.

Let `η <= 1/(168C_2K)`. For large `N` also `x_n <= 7η`. So with `μ = μ(L_0)`

`μ >= 2c_1N^{-1/6}`, `D(L_0)^{1/2} <= 7ημ`.    (4)

## 5. The pressure in the channel: `P` is not so small

So far `u_s` and `p_s` are defined in `B(x_i,z/4)`. The channel is invariant under all rotations about its axis down to its base, so there they are defined by the same mean. If `φ` is a field with divergence 0 in `H_0^1` of the channel, symmetric or not, then `A(u_s,φ) = A(u_0,φ')`, with `φ'` the mean of `φ` over the rotations, and `φ'` is in `X_{S_0}`. So `A(u_s,φ) = 0`, and Lemma 1 applies to `u_s`. The bound on `Σ` at the end of Section 2 holds for `u_s` and `p_s` too, with the same `P`. We show `P >= μ`. Let `δ = η + L_0^{-1/2}`, `L_0 >= 16`, `x' = -(L_0/4)e`.

*Outside.* On the axis in front of the tip `p_s = p_0`. At the distance `r` in front of `x_i`, `L_0/4 <= r <= r_0/2`, the ball of radius `r/2` is free of `S_0`. So `|∇p_s| = |Δu_s| <= Cr^{-5/2}|Du_s|_{L^2(B_{2r})}`. Let `r_k` be the smallest of the radii `r_0, …, r_n = L_0` with `r_k >= 2r`. As `2r >= L_0/2`, `r_k <= 2Lr`, so this is at most `Cr_k^{-2}D(r_k)^{1/2}`, and `D(r_k)^{1/2} <= |μ(r_k)|`. In each step `μ` falls at most by the factor `2/3 >= L^{-1/2}`, so `|μ(r_k)| <= (r_k/L_0)^{1/2}μ`. The sum over all `k` of `Cr_k^{-1}(r_k/L_0)^{1/2}μ` is at most `Cμ/L_0`. From the distance `r_0/2` to infinity, (H) gives `|∇p_0| <= Cr^{-2}` as in Section 3, so at most `C/z`. For large `N` this is less than `μ/L_0`. So

`|p_s(x')| <= Cμ/L_0`.    (7)

*A single ball.* Let `T` be the closed unit ball, `θ = x/|x|`, `r = |x|`. The field of a single held ball is

`U = e - (3/(4r))(e + (θ·e)θ) - (1/(4r^3))(e - 3(θ·e)θ)`, `p_U = -(3/2)(θ·e)/r^2`.

At the front point `x_f = -e` the pressure is `3/2`.

*A remark on symmetric fields.* Let `y` be a symmetric field with divergence 0 outside `T`, smooth up to the surface, `y = 0` on `T`. Then `Dy(x_f) = 0`. For the derivatives along the surface are 0; that of the normal component in the normal direction is 0 as `div y = 0`; that of the other components in the normal direction is 0 as they vanish on the axis. So `|DU| <= C|x - x_f|` in `B_2` outside `T`.

**Lemma 3 (near the ball, with a constant that doesn't depend on `L_0`).** *Let `û` be a symmetric solution in `B_{L_0}` outside `T`, `û = 0` on `T`, with mean `e` over `B_{L_0}` and `D_û(L_0)^{1/2} <= 7η`. Let `d = û - U`, with pressure `p̂ - p_U`. In `B_2` outside `T`*

`|Dd(x)| <= Cδ|x - x_f|`, `|(p̂ - p_U)(x) - (p̂ - p_U)(x')| <= Cδ`.

*Proof.* `|U - e| <= C/r` and `|DU| <= C/r^2`. So the mean of `|U - e|^2` over `B_{L_0}` is at most `C/L_0^2`, and `L_0^{-1}∫|DU|^2 <= C/L_0`. So the mean of `|d|^2` over `B_{L_0}` is at most `Cδ^2`. By interior estimates on the scale `L_0`, for `L_0/4 <= |x| <= 3L_0/4`,

`|D^kd(x)| <= CδL_0^{-k}`, `k = 0, …, 3`.

*First part.* Let `d_1` be the solution in the full ball `B_{L_0/2}` with `d_1 = d` on the sphere. It exists, as the flux of `d` through the sphere is 0. By regularity up to the sphere, on the scale `L_0`, `|d_1| <= Cδ`. So in `B_{L_0/4}`: `|D^kd_1| <= CδL_0^{-k}`, and for the pressure `q_1` of `d_1`: `|∇q_1| <= CδL_0^{-2}`. So `q_1` varies by at most `CδL_0^{-1}` in `B_{L_0/4}`.

*Second part.* `d_2 = d - d_1` is a solution between `T` and the sphere, 0 on the sphere and `-d_1` on `T`. So it has the least energy among all fields with divergence 0 and these boundary values. In `B_2` write `d_1 = curl Θ` with `|Θ| + |DΘ| + |D^2Θ| <= Cδ`, and let `ζ` be 1 on `T` and 0 outside `B_2`. The field `-curl(ζΘ)` is a competitor. So `|Dd_2|_2 <= Cδ`, with a constant that doesn't depend on `L_0`. Extended by `-d_1` into `T` and by 0 outside, `d_2` is in `L^6` with norm at most `Cδ`. On `T` its boundary values are smooth, with all derivatives at most `Cδ`. By regularity at the surface of `T`, `|Dd_2| + |D^2d_2| + |∇q_2| <= Cδ` in `B_2` outside `T`, `q_2` the pressure of `d_2`. For `2 <= |x| <= L_0/4`: `|∇q_2| = |Δd_2| <= C|x|^{-5/2}|Dd_2|_2 <= Cδ|x|^{-5/2}`. This can be integrated along the axis from `x'` to `B_2`, so `q_2` varies by at most `Cδ` between `x'` and all points of `B_2` outside `T`.

Together: the statement on the pressure, and `|D^2d| <= Cδ` in `B_2` outside `T`. As `Dd(x_f) = 0` by the remark, `|Dd| <= Cδ|x - x_f|`. ∎

*The limit `t -> 0`.* Let `η`, `L_0` and `s_0 <= 1/4` be fixed. `u_s/μ` has mean `e` over `B_{L_0}` and `D(L_0)^{1/2} <= 7η`. In `B_{L_0}` the set `S_0` differs from `T` only within `ρ <= 2tL_0`. So if we let `t` tend to 0, with any `N` for which (4) holds, then by Lemma 2 (scaled from `B_{L_0}` to `B_1`; the radius of `T` becomes `1/L_0`) the fields `u_s/μ` converge along subsequences, strongly in `H^1(B_{L_0/2})`, channel included, to fields `û` as in Lemma 3. Off `T` and the axis behind it they converge with all derivatives, locally uniformly, and so do the differences of the pressures. Let `Γ` be the part of the sphere `|x - x_f| = s_0` in the cone with half angle 45 degrees round `-e` from `x_f`. It has a positive distance from `T`. So for all small `t`, by Lemma 3, the remark and `p_U(x') = 24/L_0^2`:

- the energy of `u_s` in `B(x_f,s_0)` is at most `Cs_0^5μ^2`;    (8)
- on `Γ`: `|Du_s| <= Cs_0μ` and `p_s - p_s(x') >= (p_U - Cδ)μ >= (3/2 - Cs_0 - Cδ)μ`.    (9)

*Through the mouth.* Let `F(s)` be the energy of `u_s` in `B(x_f,s)`, channel included.

**Lemma 4.** *There are absolute numbers `L_1 >= 4` and `C_1` with `F(s/L_1) <= L_1^{-4}F(s)` for `C_1t <= s <= 1/4`.*

*Proof.* Otherwise there are, for a given `L_1`, counterexamples with `s_j <= 1/4`, `t_j/s_j -> 0`. Move `x_f` to 0, scale by `1/s_j` and normalise the energy in `B_1` to 1. In `B_1` the body is now a ball `T_j` of radius `1/s_j >= 4` with 0 on its surface, from which a channel of radius `t_j/s_j` is taken away. Along a subsequence `T_j` tends to `T_∞`, a ball of radius at least 4 or a half space. The fields `u_j` vanish on a fixed part of `B_1`, so they are bounded in `H^1(B_1)`. They have the properties (a) and (b).

The proof of Lemma 2 applies with `T_j` and `T_∞` in place of `T`, with three changes. First, a test field `φ` with compact support outside `T_∞` vanishes on `T_j` only for large `j`; this is enough. Second, `û` vanishes on `T_∞` and not on `T_j`. The surfaces are graphs over the plane through 0, so there is a map `Φ_j(ρ,s) = (ρ, s + h_j(ρ))` that takes `T_j` to `T_∞`, with `h_j -> 0` in `C^2`. In the definition of `û_j` replace `Ψ̂` and `û^φe_φ` by the fields whose coefficients at `x` are those of `Ψ̂` and `û^φe_φ` at `Φ_j(x)`. For large `j`, `Φ_j` takes `B_{7/8}` into `B_{15/16}`, where the bounds for `û` hold as well. `Ψ̂` and `DΨ̂` vanish on the surface of `T_∞`, and `D^2Ψ̂` is bounded. For a coefficient `g(ρ,s)` the second derivatives of `g(ρ,s+h_j(ρ))e_φ` contain one more term, `∂_sg·h_j'(ρ)/ρ`. It tends to 0, because `h_j'(0) = 0` and `h_j -> 0` in `C^2`. So again `û_j -> û` in `H^1(B_{7/8})`, and `û_j = 0` on `F_j`. Third, in `A(û,φ_j) = ∫_{∂T_∞}(∂_νû - p̂ν)·φ_j` the field `φ_j` vanishes on the surface of `T_j` outside the channel, and not on that of `T_∞`. But the distance of the two surfaces is at most `|h_j|`, so `|φ_j|_{L^2}` on the surface of `T_∞`, outside the channel, is at most `C|h_j|^{1/2}|Dφ_j|_2 -> 0`.

So `u_j -> û` strongly in `H^1(B_{1/2})`. `û` is a symmetric solution outside `T_∞`, vanishes on `T_∞` and has energy at most 1. By regularity at the surface, whose curvature is at most 1/4, `|D^2û| <= C` in `B_{1/2}` outside `T_∞`, and `Dû(0) = 0` by the remark. So the energy of `û` in `B_{1/L_1}` is at most `C_3L_1^{-5}`, with an absolute `C_3`. For `L_1 > C_3` this is less than `L_1^{-4}`, a contradiction. ∎

By Lemma 4 and (8), for `C_1t <= s <= s_0`

`F(s) <= C(s/s_0)^4F(s_0) <= Cs^4s_0μ^2`.    (10)

Without the symmetry this would be false, because the material could shear along the wall, and `F` would only fall like `s^3`.

*The channel behind the mouth.* As said at the start of this section, `u_s` satisfies the conditions of Lemma 1 in the channel. Divide it into slabs as there, starting inside `B(x_f,C_1t)`; we may take `C_1 >= 4`. The energy of `u_s` in all slabs but the first is at most `C` times that in the first, so at most `CF(C_1t)`, and that in the `k`-th slab is at most `Cθ^kF(C_1t)`.    (11)

*A test field.* Let `G` have divergence 0 and flux 1 towards the ring, in the region that consists of the channel up to the section `Σ`, the mouth and the cone round `-e` from `x_f` up to `Γ`. It vanishes on the walls and on the side of the cone. In the cone, for `s = |x - x_f| >= 2t`, it is `-s^{-2}f(θ)` times the outer radial unit vector `n`, with `f >= 0` smooth and integral 1. In a slab of the channel with radius `κ` its derivative has `L^2` norm at most `Cκ^{-3/2} <= Ct^{-3/2}`, in the cone `|DG| <= Cs^{-3}`, and in `B(x_f,2t)` `|DG| <= Ct^{-3}`. On `Σ` it has any fixed smooth profile. As `u_s` is a solution in this region, with the outer normals `n` on `Γ` and `e` on `Σ`,

`∫Du_s:DG = ∫_Γ(∂_nu_s - p_sn)·G + ∫_Σ(∂_eu_s - p_se)·G = ∫_Γ∂_nu_s·G + s_0^{-2}∫_Γp_sf - P + small`,

where `|small| <= e^{-N}`. So

`P = s_0^{-2}∫_Γp_sf + ∫_Γ∂_nu_s·G - ∫Du_s:DG + small`.    (12)

- By (7) and (9) the first term is at least `(3/2 - Cs_0 - Cδ)μ`, as `1/L_0 <= δ`.
- By (9) the second is at most `Cs_0μ`, as `|G| <= Cs_0^{-2}` on `Γ` and `Γ` has area `Cs_0^2`.
- The third, in the cone: the part between `s` and `2s` contributes at most `Cs^{-3/2}F(2s)^{1/2} <= Cs^{1/2}s_0^{1/2}μ` by (10). The sum over `s = 2^{-k}s_0 >= C_1t` is at most `Cs_0μ`.
- The third, in `B(x_f,C_1t)` and in the channel: by (11) at most `Ct^{-3/2}F(C_1t)^{1/2}Σθ^{k/2} <= Ct^{1/2}s_0^{1/2}μ <= Cs_0μ`.

So `P >= (3/2 - C_4s_0 - C_4δ)μ - e^{-N}` with an absolute `C_4`. Let `s_0 <= 1/(8C_4)`, and `η` and `L_0^{-1/2}` at most `1/(16C_4)`. Then for large `N`, by (4),

`P >= μ >= 2c_1N^{-1/6}`.

This contradicts (3). So (H) is false, and the Proposition is proved. ∎

*Which body and which point.* For `S`, (H) was used on `E` only, in Section 3; everywhere else it was used for `S_0`. So for every large `N` either `|U_{S_0}e| > 1` at some point outside `S_0`, or `|U_S e| > 1` at some point of the exit hole `E`.

*The constants once more.* `L`: `C/L^2 <= 1/16`. `η_0`: `2η_0 <= 1/(6C_2)`. `s_0 <= min(1/4, 1/(8C_4))`. `K`: the start of Section 4 with `η_0`. `η <= min(1/(42C_2), 1/(168C_2K), 1/(16C_4))`. `t'`: the Corollary with `ε = min(η^2,1/16)`. `L_0 >= max(16, 1/t', (16C_4)^2)`. `t`: `t <= 1/4`, `t <= t'/2`, `C_1t <= s_0`, and so small that (8) and (9) hold. `N` last.

## What is used from elsewhere

- The page `unbounded-elastic-fields-for-alpha-near-minus-one`, for the step from one body to the Theorem.
- Standard facts: existence of the minimisers and of the pressure; the equation `div b = h` in `H_0^1` for a compact family of Lipschitz shapes; interior estimates and regularity at smooth surfaces for the limit equation; the inequalities of Hardy and Sobolev. No theorem on the equation `div b = h` in thin or irregular domains is used: the potentials in Section 4 replace it.

## Credits

The question is V. Maz'ya's. From one compact set for which the field at one point is larger in absolute value than far away, smaller and smaller copies lead to an unbounded solution in a bounded domain: this step was published by Honggang Li, *Counterexamples for polyharmonic Dirichlet problems and m-harmonic capacity*, arXiv:2611.39554 (29 November 2026), Lemma 4.3, for powers of the Laplacian. There the set consists of many small balls. The paper answers Problems 32 to 35 of Maz'ya's list and doesn't treat elasticity.
