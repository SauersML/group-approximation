---
rg: 2
id: centred-disc-maximal-function-has-l1-gradient
kind: claim
title: "Reported: For every real f in W^{1,1}(R^2) the centred disc maximal function Mf has a weak gradient, and the integral of |∇Mf| is at most an absolute constant times the integral of |∇f| (OpenAI)"
---

**REPORTED (2026-12-16), not compared with the paper by a second reader.** So this page has no route. The theorem is reported from a paper of OpenAI and is not a result of this repository:
OpenAI, [*An Endpoint Gradient Bound for the Centered Disk Maximal Operator*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/An-Endpoint-Gradient-Bound-for-the-Centered-Disk-Maximal-Operator-September-26-2026/article.pdf), 26 September 2026, Theorem 1.1.

**Statement.** For a locally integrable function `f` on the plane let `Mf(x)` be the supremum, over all radii `r > 0`, of the mean of `|f|` over the disc with centre `x` and radius `r`. There is an absolute constant `C` such that for every real-valued `f` in `W^{1,1}(R^2)` the function `Mf` is locally integrable, lies in `W^{1,1}_loc(R^2)`, and satisfies

`∫ |∇Mf| dx ≤ C ∫ |∇f| dx`.

**The question it answers.** Hajłasz and Onninen asked whether this gradient estimate holds (their Question 1). The theorem answers the case of centred discs in the plane: yes.

For `1 < p < ∞` Kinnunen proved that the operator is bounded on `W^{1,p}`; that argument does not work for `p = 1`. For `p = 1` the paper names, among others, these earlier results. In dimension one: Tanaka, and Aldaz and Pérez Lázaro, for intervals that need only contain the point, and Kurka for centred intervals. In higher dimensions: Luiro for radial functions and balls that need only contain the point, and Weigt for cubes with sides parallel to the axes that need only contain the point.

**What it gives us.** No page of ours uses it yet.

**What it leaves open.** The theorem is about discs in the plane only, and the best constant is not determined. `Mf` itself need not be integrable over the whole plane, as the paper points out.

**What we checked.** The author of this page read the statement of the theorem and the introduction in the paper, not the proof. OpenAI's list names a Lean proof of the theorem ([scope page](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/085.md)); we did not run it.
