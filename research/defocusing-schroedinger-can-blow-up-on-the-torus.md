---
rg: 2
id: defocusing-schroedinger-can-blow-up-on-the-torus
kind: claim
title: "For some odd power p the defocusing nonlinear Schroedinger equation on the twelve-dimensional torus has a nonempty open set of initial data in a Sobolev space whose solutions blow up in finite time (OpenAI)"
---
**ESTABLISHED (literature import)** by `defocusing-schroedinger-blow-up-via-openai`. The theorem is due to
OpenAI, [*Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus*](https://github.com/openai/math/tree/main/preprints/Stable-Self-Similar-Blowup-for-a-Supercritical-Defocusing-Schrodinger-Equation-on-the-Torus-September-24-2026), 24 September 2026.

**In plain words.** In a defocusing Schroedinger equation the nonlinear term pushes the wave apart, and one might expect that smooth waves stay smooth for ever. It was known that this can fail. Here is an equation of this kind, in dimension twelve and with a high power, for which a wave becomes infinitely high at a point after a finite time, and this still happens, perhaps at another point and time, if one changes the start a little in any direction.

**Statement.** Let `T^12` be the torus `(R/2 pi Z)^12`, and for odd `p` consider `i u_t + Laplace(u) = |u|^(p-1) u` on it. There are an odd `p >= 3`, an integer `k > 8` and a nonempty open set `U` in `H^k(T^12; C)` such that for every start in `U` the solution exists as a continuous curve in `H^k` up to some finite time `T > 0` and not beyond. More exactly there are a point `x` and a number `c > 0` with
`(T - t)^(1/(p-1)) |u(t, x)| -> c` for `t` to `T`.

It follows that for this `p` and `k`, and for every `a > k + 6`, the random start with independent standard complex Gaussian Fourier coefficients times `(1 + |n|^2)^(-a/2)` blows up in finite time with positive probability.

**History, as told in the paper.** Tao had such a blowup for a specially made system with a force. For the equation itself Merle, Raphael, Rodnianski and Szeftel had it on the whole space in the dimensions 5, 6, 8 and 9 with the powers 9, 5, 3 and 3, under a condition on the profile and for a family of starts of finite codimension, and Cao-Labora, Gomez-Serrano, Shi and Staffilani on the torus and the space in dimension eight for the cubic equation, again with finite codimension. Buck, Carballeira,
Gomez-Serrano and Shi had blowup of the present self-similar type in dimensions three, four and five in September 2026, with finite codimension. None of these theorems gives an open set of starts; for a defocusing equation this is what is new here. For focusing equations, where the nonlinear term pulls the wave together, open sets of starts with blowup of this type were known (Merle, Raphael and Szeftel; Li). The question on random starts is motivated by an open problem of Deng, Nahmod and Yue; the paper says that its own form of the question is not theirs word for word.

**What it gives us.** No page here depends on it yet.

**Not said.** The paper gives no value for `p`. It does not claim that a random start blows up with probability one, and it proves nothing new on the cubic equation or on other dimensions.
