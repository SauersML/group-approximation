---
rg: 2
id: six-vertex-heights-have-a-free-field-limit
kind: claim
title: "The heights of the six-vertex model with a = b = 1 and 0 < c <= 2 in the balanced plane state converge to the Gaussian free field with variance factor 1/arcsin(c/2) (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*The Gaussian free field limit of the balanced six-vertex model with variance multiplier 1/arcsin(c/2)*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Gaussian-free-field-limit-of-the-balanced-six-vertex-model-with-variance-multiplier-1-over-arcsin-c-over-2-September-23-2026/The-Gaussian-free-field-limit-of-the-balanced-six-vertex-model-with-variance-multiplier-1-over-arcsin-c-over-2-September-23-2026.pdf), 23 September 2026, Theorem 1.1.

**Statement.** Put an arrow on every edge of the square lattice such that two arrows enter and two leave each vertex. A vertex whose two horizontal arrows both point to it or both point away has weight `c`, the others have weight 1. The height function changes by one across every arrow. For every `c` in `(0, 2]` the model on tori in which every column has as many arrows to the left as to the right has a limit in the plane, if first the width and then the height of the torus tends to infinity. In this plane state the heights at scale `1/δ`, up to an additive constant,
converge as `δ -> 0` to `σ(c)` times the Gaussian free field whose Green kernel is `-(1/2π) log|x - y|`, where `σ(c)^2 = 1/arcsin(c/2)`. The convergence is in law, for integrals against measures of total mass zero and finite energy, in negative Hölder and Sobolev spaces on bounded open sets, and for the joint moments of height differences.

**The question it answers.** The Gaussian description of the six-vertex heights in the critical range. The paper names as known the free-fermion point `c = √2`, where the model is one of dimers (Kenyon), results near this point (Falco; Giuliani, Mastropietro and Toninelli), and for `1 <= c <= 2` that the heights fluctuate like the logarithm of the distance (Duminil-Copin, Karrila, Manolescu and Oulamara). For `√3 <= c <= 2` Duminil-Copin, Kozlowski, Lammers and Manolescu have a theorem on convergence to the Gaussian free field with the same constant, in a preprint of 6 March 2026 ([arXiv:2603.06268](https://arxiv.org/abs/2603.06268)). According to the OpenAI paper, one input of theirs, on rotational invariance, is listed there as in preparation. The OpenAI paper supplies this input at `c = 2` and otherwise uses their argument at that point; for `1 <= c < 2` it uses their theorem on the constant. For `1 < c < 2` a formula of the physicists Di Francesco, Saleur and Zuber agrees with the constant.

**What it gives us.** No page of ours uses the theorem yet.

**What it leaves open.** Other slopes and other Gibbs states: the paper says that it is about this one plane state and claims no uniqueness.
