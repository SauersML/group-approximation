---
rg: 2
id: elastic-fields-are-unbounded-for-large-alpha
kind: claim
title: "Maz'ya's Problem 42 on elastic fields: no for all sufficiently large alpha, that is for nearly incompressible materials, whatever the constant depends on; yes for -0.85899... <= alpha <= 27.63347... with a constant that depends on alpha and q; in between it is open"
artifacts: []
distinct_from:
  elastic-fields-are-bounded-in-arbitrary-domains: "That page proves the yes. This one proves the no for large alpha and puts the two together."
  unbounded-elastic-fields-for-alpha-near-minus-one: "That page has the no near alpha = -1, where no real material lies, by thin needles. Here alpha is large, the materials are real, and the held set is of another kind."
---

**In short.** V. Maz'ya asks whether the inequality `|u|_∞ <= C|Lu|_p^{1/2}|∇u|_q^{1/2}`, `1 < q < 3`, `p = q/(q-1)`, holds for elastic fields in every domain of `R^3`. For all sufficiently large `α`, that is for nearly incompressible materials, it doesn't: there is a bounded, connected domain, smooth except at one point of its boundary, in which it fails for every `q` and every constant, even one that depends on the domain. For `-0.85899... <= α <= 27.63347...` it does hold in every domain, with a constant that depends on `α` and `q`. This is a weaker yes than the printed words ask for. They call `C` a constant that depends only on `α`, and one constant for all `q < 3` exists for no `α`: smoothed versions of `log(1 + log(1/|x|))e`, cut off near the unit sphere, have bounded norms on the right side for `q = 3`, `p = 3/2`, but aren't bounded together. For values between 27.63 and the unknown number `α_1` from which on the answer is no, the question is open.

**Status, 2026-12-18.** AI proof, AI review. One AI reader who had not seen the work before read the whole proof, and afterwards every change made since, and finds it correct. A second AI reader, also new to it, read Lemmas 2 and 4, Section 3, the start of Section 4 and the step from one body to the theorem, and finds them correct; before finishing, this reader had seen the older review of that last step. Two AI readers of earlier drafts, one of them started by the author, helped to improve the proof and find it correct. As first written, the body had a slit through which the channels leaked; readers found it, and it is closed. No human expert has read the proof, and nothing is checked in Lean.

**In plain words.** Hold an elastic body fixed along its surface and push it inside with a smooth force. Must the displacement stay bounded, whatever the surface looks like? For most materials the answer is yes, with a bound that doesn't depend on the shape. For materials that hardly change their volume under pressure it is no. The surface that does it is made of bodies that work like a hydraulic press: many small mouths collect pressure, and thin tubes lead it to one hole, where it pushes the material. At some point near such a body, or near the same body with its channels closed, the material moves further than far away. Smaller and smaller copies, each placed round such a point of the one before, make the displacement as large as one likes.

## Statement

`Lu = -Δu - α∇div u` in `R^3`, `α = 1/(1-2ν) > -1`, `ν` Poisson's ratio. V. Maz'ya's Problem 42 asks whether the inequality

`|u|_∞ <= C|Lu|_p^{1/2}|∇u|_q^{1/2}`, `1 < q < 3`, `p = q/(q-1)`

holds in every domain of `R^3`, for the `α` for which it wasn't known.

**Theorem.** *There is a number `α_1` with the following properties.*
1. *For `-0.85899... <= α <= 27.63347...` the inequality holds in every domain, for `u` in `W_0^{1,2}` with finite right side, with a constant that depends on `α` and `q` only.*
2. *For every `α >= α_1` there are one bounded domain `Ω` and one `u` in `W_0^{1,2}(Ω)` with `Lu` smooth and with compact support in `Ω`, `u` in `W_0^{1,q}(Ω)` for every `q < 3`, and `u` unbounded. So in this `Ω` the inequality fails for every `q` and every constant. The boundary of `Ω` is smooth except at one point.*
3. *For `α >= α_1` there is also no constant that serves all bounded open sets with smooth boundary, for any `q`.*

| `α` | does the inequality hold in all domains, with `C` depending on `α` and `q`? |
|---|---|
| `-1 < α < -0.90616...` | no: `unbounded-elastic-fields-for-alpha-near-minus-one` |
| `-0.90616... <= α < -0.85899...` | open |
| `-0.85899... <= α <= 27.63347...`; this contains every `ν` from -1 to 0.4819, which is `1/3 <= α <= 27.63347...` | yes: `elastic-fields-are-bounded-in-arbitrary-domains` |
| `27.63347... < α < α_1` | open |
| `α >= α_1`, nearly incompressible | no: this page |

Proof of 2 and 3: `elastic-fields-are-unbounded-for-large-alpha-proof`.

## Why it is true

A small held ball in material that is displaced by 1 has a pressure of about 1 over its radius in front of it. So small bodies make large pressure. Take `N` balls of radius 1 and lead the pressure in front of each through a fine channel into a common tube. The `N` channels together let as much through as one hole of radius `N^{1/3}`. So a fixed share of the pressure arrives there, and in the hole the material moves by about `N^{1/3}`.

The tubes hold the material back, so the balls feel less than the full displacement. The tubes are made so thin, compared with their length and distance, that this costs at most the factor `N^{1/6}`. So for large `N` the hole wins.

This is the idea. The proof is by contradiction and shows a little less: either the body with closed channels already has a point outside it where the displacement is longer than far away, or the open body has one in its exit hole. It doesn't say which. One such point is enough.

For smaller `α` the material in the tubes gives way under pressure, and the pressure gets lost on its way. This fits with part 1.

## What this doesn't show

- *No value of `α_1`.* The proof lets `N` and then `α` grow without a bound.
- *No numerical support.* We searched numerically for good bodies of this kind in a crude model of the limit `α -> ∞`, for `N` from `10^4` to `10^{12}`. The best displacement found in the exit hole, as a fraction of the one far away, first rose with `N`: about 0.12 at `N = 10^4`, 0.21 at `10^5`, 0.33 at `10^6` and 0.46 at `10^7`. At `10^8` it was 0.45. We can't explain why the rise stops there. The best designs at `10^8` lie close to the smallest distance between tubes that the search allowed. On finer grids these values changed by at most 0.06. A value above 1 was never found. At `N = 10^9` the values found were smaller, and from `10^{10}` on the calculation gave no usable result. So the search doesn't show the growth that the proof claims for large `N`. It doesn't contradict it either: the proof takes tubes that are far longer, compared with their width, than the search allowed, and it names no `N` from which on it works.
- *Nothing on tame boundaries.* For boundaries that are piecewise smooth without cusps fields are bounded for every `α >= 0`, by V. G. Maz'ya and B. A. Plamenevskii (1983), and near compact subsets of smooth surfaces by `elastic-fields-stay-bounded-near-held-sets-in-surfaces`. Here infinitely many bodies come close to one point.

## What was known, and what is added

- *The question* is V. Maz'ya's: *Seventy Five (Thousand) Unsolved Problems in Analysis and Partial Differential Equations*, Integral Equations Operator Theory 90 (2018), article 25, Section 5.21, Problem 42, p. 23. G. Luo and V. Maz'ya, [arXiv:1505.02339](https://arxiv.org/abs/1505.02339), begin with it: "An important open problem in the mathematical theory of linear elasticity is whether solutions of the elasticity system, when supplemented with homogeneous Dirichlet boundary conditions and sufficiently smooth right-hand side data, are uniformly bounded in arbitrary domains."
- *The yes.* The method is Luo and Maz'ya's. They have it for `-0.194 < α < 1.524`; the wider range is explained on the page for part 1.
- *From one body to an unbounded field.* Honggang Li, *Counterexamples for polyharmonic Dirichlet problems and m-harmonic capacity*, [arXiv:2611.39554](https://arxiv.org/abs/2611.39554) (29 November 2026), answers Problems 32 to 35 of the same list for `(-Δ)^m`, with `m = 2` in dimension 9 and higher or `m >= 3` in dimension `2m+3` and higher. The plan is the same as here. First comes a compact set, there a union of many small balls with centres on a sphere, for which the field at one point is larger in absolute value than far away (Theorem 1.1). Then smaller and smaller copies of it are taken out of a ball, and the solution is unbounded (Lemma 4.3). The page for `α` near -1 carries out the second step for elasticity; there the copies are also turned, because the field is a vector.
- *What is added here* is the first step for elasticity in `R^3`: a held body near which the material moves at one point further than far away, for large `α`. It works by pressure, which a single equation doesn't have.
- *Engineers know the effect in another setting.* In a thin layer of liquid between two plates, a ring can be built so that the slow motion inside it is faster than outside: F. Yang, Y. Zhou, P. Jin, L. Xu, G. Dai and J. Huang, *Free-form intelligent hydrodynamic metamaterials enabled by extreme anisotropy*, [arXiv:2412.02964](https://arxiv.org/abs/2412.02964) (2024), by calculation and simulation, with a ring in which the layer is by turns higher and blocked. As an earlier device of this kind they name J. Park, J. R. Youn and Y. S. Song, *Metamaterial hydrodynamic flow concentrator*, Extreme Mech. Lett. 42 (2021), 101061, of which we know only the title. The paper of 2024 has no theorem and no body in free space.

- *Search:* OpenAlex and MathOverflow were searched on 18 December (Maz'ya's problem 42, the Lamé system, unbounded solutions, held bodies, Poisson ratio) and found nothing earlier. Not searched: MathSciNet and Google Scholar.
