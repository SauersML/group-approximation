---
rg: 2
id: categoricity-threshold-fails-under-ch
kind: claim
title: "If the continuum hypothesis holds, some abstract elementary class with countable Loewenheim-Skolem number is categorical in all sufficiently large cardinals but not in the Hanf number beth_((2^aleph_0)^+) (OpenAI)"
---
**ESTABLISHED (literature import)** by `categoricity-threshold-fails-under-ch-via-openai`. The theorem is due to
OpenAI, [*A CH obstruction to a prescribed categoricity threshold*](https://github.com/openai/math/tree/main/preprints/A-CH-Obstruction-to-a-Prescribed-Categoricity-Threshold-September-24-2026), 24 September 2026.

**In plain words.** Take a class of structures such as "all vector spaces over a given field". It may happen that there is only one member of a certain size. Shelah asked whether there is a point from which on "for one size" means "for all sizes", and whether this point can be named in advance. For the size that was proposed the answer is no, if one assumes the
continuum hypothesis. So the proposal cannot be proved from the usual axioms of set theory, unless these are contradictory.

**Statement.** Assume the continuum hypothesis. There is an abstract elementary class `K` in a countable relational language with finitary symbols, with Loewenheim-Skolem number `aleph_0`, such that

1. `K` has at least two nonisomorphic models of size `beth_(omega_2)`, which under this hypothesis is the proposed threshold `beth_((2^aleph_0)^+)`;
2. `K` has exactly one model, up to isomorphism, of each size from `beth_((2^aleph_1)^+)` on.

So categoricity in one size above the proposed threshold does not give categoricity in every size from the threshold on. If the axioms ZFC are consistent, they do not prove this form of Shelah's conjecture.

**History, as told in the paper.** The model is Morley's theorem on complete first-order theories in a countable language: if there is only one model of one uncountable size, there is only one of every uncountable size. Shelah introduced abstract elementary classes in the 1970s. Under further hypotheses on the class, amalgamation and tameness, categoricity does go down to the proposed threshold from a successor cardinal above it (Vasey). The construction here has a close predecessor in examples of Hart and Shelah, and it shares ideas with the coloring classes of Kolesnikov and Lambie-Hanson. Grossberg had already kept apart the question with the proposed threshold and the one with some threshold. A preprint by Espindola of 2023 claims the transfer at the proposed threshold for all
abstract elementary classes; the paper says that under the continuum hypothesis its construction has the opposite conclusion at this threshold. In version 1 of that preprint it names one step (a large model should give a point of a certain smaller topos) which for its class cannot be done in the canonical way. It adds that this does not prove that there is no such point, and that it does not examine other ways to construct one, or what further hypotheses would repair the argument. We have not opened that preprint.

**What it gives us.** It belongs next to `eventual-categoricity-holds-for-aecs`: for every infinite cardinal there is one threshold that works for all abstract elementary classes whose Loewenheim-Skolem number is at most this cardinal, but under the continuum hypothesis the proposed number is not always large enough. No other page depends on it.

**Not said.** The paper does not show that the proposed threshold fails without the continuum hypothesis, nor that it is consistent that it works. The class has neither amalgamation nor joint embedding.
