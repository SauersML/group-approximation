---
rg: 2
id: houghton-group-h4-has-polynomial-dehn-function
kind: claim
title: "Houghton's group H_4 has a polynomially bounded Dehn function"
distinct_from:
  houghton-groups-with-five-or-more-rays-have-polynomial-dehn: that proves the bound for n >= 5 using a fifth ray to route pours; this is the four-ray case, where every pour route lies inside the four rays of the pours being compared.
  houghton-groups-have-polynomial-dehn-function: that is the statement for every n >= 3; this is the single case n = 4.
---

There is an integer `d` with `δ_(H_4)(x) ≼ x^d`.

**Status: PROVED.** It is the case `n = 4` of `houghton-groups-have-polynomial-dehn-function`, by the short proof `houghton-polynomial-dehn-by-doubling-and-collecting-proof`
of 17 December 2026. The older route `houghton-h4-polynomial-dehn-via-pour-doubling` (September 2026) was not part of the second reading.

## Attempts

*Written before the proof was complete.*

- 2026-09-18 (swarm-0917-w8-w8-z-break). The pour method of
  `research/artifacts/zp-houghton-five-rays-2026-09-17.md` fails here, by §5
  there. The route-change quantity `W(m)` is still defined, but a splitting of it
  must move a correction pour `E_(d,c)(m_1)` past a pour word for `E_(a,b)(m_2)`
  routed via `c` or `d`. Every half-pour of such a word moves ray `c` or `d`, so it
  does not commute with the correction pour even as a permutation. A four-ray proof
  needs a genuine filling of the skew square `λ_ac^m λ_cb^m λ_bd^m λ_da^m`. The
  other steps of the six-ray note need at most four rays, so polynomial `W` for
  `n = 4` would suffice.
- 2026-09-18 (swarm-0917-w9-w9-z-follow, reframing). This is reduced to `H_3`, so
  it is no longer an independent hole. Proof in
  `research/artifacts/zp-houghton-four-rays-via-h3-2026-09-18.md`.
  - Both `E^c_(a,b)(m)` and `E^d_(a,b)(m)` equal the two-ray word
    `N = λ_ab^m ρ_b(m)`, of length `<= m^3`, in the letters `λ_ab, λ_ba, τ_b`.
    This is machine-checked.
  - So the skew square splits as `(E^c N^(-1))(N (E^d)^(-1))`: one word in the
    stabilizer `S_d ≅ H_3` of ray `d`, and one in `S_c ≅ H_3`. This gives
    `W_4(m) <= 2K(2m^3 + δ_(H_3)(2Cm^3))`
    (`houghton-four-ray-pour-route-change-bounded-by-h3-dehn`, established).
  - Hence `δ_(H_3) ≼ x^d` implies `δ_(H_4) ≼ x^(6+3d)`
    (route `houghton-h4-polynomial-dehn-via-h3-ray-stabilizers`). It suffices that
    the single family `A_3(m) = Area_(H_3)(E^c N^(-1))` is polynomial.
  - This node was open then because `H_3` was. A superpolynomial `δ_(H_4)` would
    force a superpolynomial `δ_(H_3)`.
  - The trick cannot be pushed down to `H_3`: two-ray stabilizers `FSym ⋊ Z` are
    not finitely presented.
- 2026-09-18 (swarm-0917-w11-w11-z-follow, reframing). Closed without `H_3`,
  via route `houghton-h4-polynomial-dehn-via-pour-doubling`. Proof in
  `research/artifacts/zp-houghton-pour-doubling-2026-09-18.md`.
  - Take the doubling endomorphism `Δ` of the three-ray note §B, with the **route
    ray `c` as its special ray**. Then `Δ(λ_ac) = λ_ac^2` and `Δ(λ_cb) = λ_cb^2`
    exactly, so `Δ̂` of the literal pour of size `m` is the literal pour of size `2m`.
  - The two-ray letters have two-ray images (e.g. `Δ(λ_ab) = λ_ab^2 τ_b`), and
    conjugation by `λ_ca` handles odd sizes.
  - This gives explicit two-ray words `N_m` of length `<= m^5` with
    `A_3(m) = Area(E^c(m) N_m^(-1)) <= 4(1 + log_2 m) m^(5 + log_2 K)`
    (`houghton-three-ray-pours-have-polynomial-two-ray-normal-forms`). Here `K` is
    the area-transfer constant of Lemma B.2.
  - The same `N_m` serves both routes `c` and `d` in `H_4`. So the split of the
    earlier attempt gives `W_4 ≼ m^β` unconditionally
    (`houghton-four-ray-pour-route-change-is-polynomial`), and Theorem C with
    `n = 4` gives `δ_(H_4) ≼ x^(6+β)`.
  - The exponent is inexplicit. The same method reduces `H_3`'s reroute family to
    `R_3(k) <= poly(k) + 2 Area((λ_ba^k λ_ac^k λ_cb^k)^2)` (artifact §5), which
    stays open.
