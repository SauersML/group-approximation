---
rg: 2
id: falconer-distance-conjecture-holds
kind: claim
title: "A compact subset of R^d, d >= 2, of Hausdorff dimension greater than d/2 has a set of distances of positive Lebesgue measure (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*The Falconer distance conjecture in all dimensions*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Falconer-distance-conjecture-in-all-dimensions-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** Let `d >= 2` and let `E` be a compact subset of `R^d` with Hausdorff dimension greater than `d/2`. Then the set of all distances `|x - y|`, `x, y` in `E`, has positive Lebesgue measure.

**The question it answers.** Falconer's distance conjecture. Falconer had it for dimension greater than `(d+1)/2`. The best of the earlier bounds that the paper lists are `5/4` in the plane (Guth, Iosevich, Ou and Wang) and `d/2 + 1/4 - 1/(8d+4)` for `d >= 3` (Du, Ou, Ren and Zhang); both hold in a stronger form, for the distances from one suitable point of `E`.

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** The same for the distances from a single point of `E`; the paper makes no claim on these at the threshold `d/2`. The inequality in the theorem is strict because of lattice-type examples of Falconer at dimension `d/2`.
