---
rg: 2
id: one-phase-bernoulli-critical-dimension-is-seven
kind: claim
title: "Minimizers of the one-phase Bernoulli energy have smooth free boundaries in dimension at most six, and in dimension seven they need not (OpenAI)"
---
**ESTABLISHED (literature import)** by `one-phase-bernoulli-critical-dimension-is-seven-via-openai`. The theorem is due to
OpenAI, [*The critical dimension for one-phase Bernoulli minimizers*](https://github.com/openai/math/tree/main/preprints/The-critical-dimension-for-one-phase-Bernoulli-minimizers-September-24-2026), 24 September 2026.

New in this paper are the dimensions five and six. The dimensions up to four and the example in dimension seven (De Silva and Jerison) were known; see the history.

**In plain words.** A liquid wets a part of a region, and the edge of the wet part settles so that a certain energy is as small as possible. Is this edge smooth? In space, and in up to six dimensions, it is. In seven dimensions it can have a sharp point.

**Statement.** All functions here are square integrable, together with their first derivatives, on the balls that are used. For a function `u >= 0` on an open set `D` in `R^n` and a ball `B` in `D` let `J(u, B)` be the integral over `B` of `|grad u|^2 + 1_(u > 0)`. Call `u` a minimizer if `J(u, B) <= J(v, B)` for all balls `B` whose closure is in `D` and all `v >= 0` with the same boundary values on `B`.
1. Let `u` be a minimizer on `R^n`, not zero, with `u(rx) = r u(x)` for all `r > 0`. If `n <= 6`, then `u(x) = max(x . e, 0)` for a unit vector `e`. For `n = 7` there is such a `u` that is not of this form.
2. Let `n >= 2` and let `u` be a minimizer on `D`. The boundary of the set `u > 0` inside `D` is smooth outside a set `E` of singular points. This `E` is empty for `n <= 6`, has only finitely many points in each compact part of `D` for `n = 7`, and has Hausdorff dimension at most `n - 7` for `n >= 7`. For each `n >= 7` there is a minimizer on `R^n` for which the dimension is `n - 7`.

**History, as told in the paper.** The theory begins with Alt and Caffarelli; Weiss reduced the question to part 1. The example in dimension seven is by De Silva and Jerison. In dimension three part 1 is by Caffarelli, Jerison and Kenig, and in dimension four by Jerison and Savin. New are dimensions five and six. Partial results there: Fernandez-Real and Yu (preprint of 2025) have smooth free boundaries up to dimension six for almost every member of a suitable growing family of boundary values, and Firester, Tsiamis and Wang (preprint of 2026) showed that certain cones with many symmetries are unstable up to dimension six. The latter also have a second example in dimension seven.

**What it gives us.** No page here depends on it yet.

**Not said.** Solutions that are only stable, not minimizing, are not classified here in dimensions five and six.
