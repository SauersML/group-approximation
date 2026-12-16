---
rg: 2
id: smooth-map-with-simple-lebesgue-spectrum
kind: claim
title: "Some smooth volume-preserving diffeomorphism of the three-torus has an orbit of one function that is an orthonormal basis of all functions of mean zero (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*A smooth three-torus diffeomorphism with simple Lebesgue spectrum*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-smooth-three-torus-diffeomorphism-with-simple-Lebesgue-spectrum-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1 and Corollary 6.1.

**Statement.** There are a `C^∞` diffeomorphism `T` of the three-torus that preserves the normalized volume, and a real function `f` of mean zero in `L^2`, such that the functions `f ∘ T^n`, `n` in `Z`, are an orthonormal basis of the
space of all functions of mean zero in `L^2`. This `T` is ergodic and mixing, and its entropy is zero.

**The question it answers.** Banach's problem on simple Lebesgue spectrum, in the form for probability spaces. The paper says that the form recorded by Ulam, on the real line, is a different one.

**What it gives us.** In the language of representations: the group `Z` has a probability-measure-preserving action whose mean-zero part is exactly one copy of the regular representation. For a Bernoulli shift of an infinite
group the regular representation occurs infinitely often. For `Z` a finite multiplicity forces entropy zero (a theorem of Rokhlin that the paper uses), so such an example has to be far from Bernoulli.

**What it leaves open.** The same question for other infinite groups: does `G` have an ergodic action whose mean-zero part is one copy of the regular representation of `G`? The paper names one result nearby: Guenais has an action of a
countable abelian group with simple spectrum of mixed discrete and Haar type. We have not looked for more literature.
