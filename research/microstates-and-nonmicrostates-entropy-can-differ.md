---
rg: 2
id: microstates-and-nonmicrostates-entropy-can-differ
kind: claim
title: "Voiculescu's two free entropies can differ although both are finite (OpenAI)"
---
**ESTABLISHED (literature import)** by `microstates-nonmicrostates-entropy-differ-via-openai`. The theorem is due to
OpenAI, [*A finite-entropy separation of microstates and nonmicrostates free entropy*](https://github.com/openai/math/tree/main/preprints/A-finite-entropy-separation-of-microstates-and-nonmicrostates-free-entropy-September-25-2026), 25 September 2026.

**In plain words.** There are two ways to measure how much freedom a family of noncommuting variables has. One counts the finite
matrices that imitate the family (`chi`), the other watches how the family reacts to added noise (`chi*`). It was known that
`chi <= chi*`, and that they agree for one variable. They do not always agree, not even when both are finite.

**Statement.** There are an integer `n >= 2` and a bounded self-adjoint `n`-tuple `X` in a von Neumann algebra with a faithful
normal tracial state such that `-infinity < chi(X) <= chi*(X) - 1/2 < infinity`. Here `chi` is the original microstates entropy,
with a cutoff in operator norm and a limsup over the matrix sizes.

**What it gives us.** `chi > -infinity` says that the tuple has plenty of matrix models. So the gap has nothing to do with
missing finite models: even for families that matrices imitate well, `chi*` can overcount them. A lower bound
for `chi*` is therefore not a lower bound for the number of matrix models. For tuples without any finite
models a gap was known before, with `chi = -infinity` (discussed by Jekel and Pi, as the paper says).

**Not said.** The number `n` is large and fixed; small numbers of variables are not treated.
