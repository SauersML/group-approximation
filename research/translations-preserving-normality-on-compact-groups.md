---
rg: 2
id: translations-preserving-normality-on-compact-groups
kind: claim
title: "Reported: on a compact metrizable group with an ergodic surjective endomorphism, translation by y keeps all normal points normal if and only if every empirical limit of y has entropy zero (Pouly)"
---
**Source.** Contributed by Brice Pouly: *Which translations preserve normality on compact groups?*, <https://hexagonmath.org/abs/2612.02260v1>, 15 December 2026, Theorem 1.1 and Corollary 1.2.

**Status.** Reported, not refereed. Hexagon marks the text "Primarily AI-generated text. Human understanding: no parts" and says that OpenAI Codex (GPT-6) was used to develop and write the proofs, which it calls "proposed proofs without formal verification".

**What we checked** (16 December 2026). We read the statements and the introduction. We did not check the proof. There is therefore no route to this claim.

## Statement

Let `G` be a compact metrizable group with Haar probability `λ`, and `T : G → G` a continuous surjective endomorphism that is ergodic for `λ`. A *Reiter sequence* is a sequence `w` of probability measures `w_m` on `{0, 1, 2, ...}` such that the sum over `n` of `|w_m(n) - w_m(n-1)|` tends to 0 (with `w_m(-1) = 0`); the uniform measures on `{0, ..., m-1}` are one. The *empirical limits* of a point `y` are the weak limits of the measures `Σ_n w_m(n) δ_(T^n y)` along subsequences; they are `T`-invariant. The point `y` is *normal* if `λ` is its only empirical limit, and *deterministic* if all its empirical limits have entropy zero.

**Theorem 1.1 (reported).** For every such `G`, `T` and `w` and every `y` in `G` the following are equivalent: `yx` is normal for every normal `x`; `xy` is normal for every normal `x`; `y` is deterministic.

**Corollary 1.2 (reported).** Conjugation by `b` maps normal points to normal points if and only if the class of `b` in `G/Z(G)` is deterministic for the induced map, where `Z(G)` is the centre.

## What it answers, by the source

- For addition of real numbers and multiplication by `q` on the circle this is a theorem of G. Rauzy.
- For ordinary averages on compact abelian groups of finite entropy it answers Question 1.4 of T. Downarowicz and B. Weiss. For Følner sequences it answers Questions 6.7 and 6.15 of V. Bergelson and Downarowicz. No assumption of finite entropy is made.
