---
rg: 2
id: block-sensitivity-can-exceed-sensitivity-squared
kind: claim
title: "For some Boolean functions block sensitivity grows faster than the square of sensitivity (OpenAI)"
---
**ESTABLISHED (literature import)** by `block-sensitivity-above-sensitivity-squared-via-openai`. The theorem is due to
OpenAI, [*A superquadratic separation between sensitivity and block sensitivity*](https://github.com/openai/math/tree/main/preprints/A-superquadratic-separation-between-sensitivity-and-block-sensitivity-September-25-2026), 25 September 2026.

**In plain words.** A function has many yes-or-no inputs and a yes-or-no answer. Its sensitivity is the largest number of single inputs that can each change the answer. Its block sensitivity allows changing groups of inputs together, as long as the groups do not overlap. The second
number can be larger. It had been suggested that it is never more than the square of the first. It can be more.

**Statement.** Let `s(f)` be the sensitivity and `bs(f)` the block sensitivity of a Boolean function `f` on `{0, 1}^n`. For every `C > 0` there is a nonconstant `f`, defined on all inputs, with `bs(f) > C s(f)^2`. There are even a fixed number `t > 2` and
functions with unbounded `bs(f)` such that `bs(f) >= s(f)^t`.

**History, as told in the paper.** Nisan and Szegedy suggested the bound `bs(f) <= s(f)^2`. Rubinstein had functions with `bs(f)` of order `s(f)^2`, improved by Virza and by Ambainis and Sun, whose functions have about `(2/3) s(f)^2`. That `bs(f)` is at most `s(f)^4` follows from Huang's proof of
the Sensitivity Conjecture together with a step of Tal; Wellens improved the constant. Ambainis and Prusis had noted that a single function with `bs(f) > s(f)^2` would give an exponent larger than two by iteration. The construction is adapted from one of Meiburg for another quantity (spectral sensitivity), for which Meiburg credits an AI model, GPT-5.6-Sol, with the ideas on gated tournaments.

**What it gives us.** No page here depends on it yet.

**Not said.** The paper does not find the best exponent; it lies between this `t` and `4`.
