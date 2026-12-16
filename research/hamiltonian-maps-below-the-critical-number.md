---
rg: 2
id: hamiltonian-maps-below-the-critical-number
kind: claim
title: "A smooth Hamiltonian diffeomorphism of the complex quadric threefold has exactly 3 fixed points, while every smooth function on this manifold has at least 4 critical points (OpenAI)"
distinct_from:
  hamiltonian-fixed-points-below-stable-morse: "there all fixed points are nondegenerate and the comparison is with Morse functions; here a fixed point is degenerate and the comparison is with all smooth functions"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Three fixed points on the symplectic quadric threefold*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-degenerate-counterexample-to-the-critical-number-Arnold-bound-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** Let `Q_3` be the complex quadric `z_0^2 + ... + z_4^2 = 0` in `CP^4` with the restricted Fubini--Study form, a closed symplectic manifold of real dimension six. There is a smooth Hamiltonian diffeomorphism of `Q_3` with exactly three fixed points. At least one of them is degenerate. The least number of critical points of a smooth function on `Q_3` is four, and this is also the rational cup length of `Q_3`, with the unit counted.

**A related example.** The paper names a preprint of H. Jiao, *A smooth Hamiltonian diffeomorphism with two fixed points on S^2 × S^2* ([arXiv:2609.33626](https://arxiv.org/abs/2609.33626)), of 27 September 2026, made by another method. We have not read it.

**The question it answers.** Arnold's fixed-point conjecture in the form without nondegeneracy: that a Hamiltonian diffeomorphism has at least as many fixed points as a smooth function must have critical points, or at least as many as the cup length. Both forms are false. The paper notes that its example contradicts Theorem 1.5 of a preprint of R. Ma ([arXiv:0808.0613](https://arxiv.org/abs/0808.0613)), which asserted that the least number of fixed points always equals the least number of critical points. The number three is the least possible on `Q_3`, by a theorem of Gong. The critical-number bound is true if the symplectic class and the first Chern class vanish on `π_2` (Rudyak and Oprea).

**What it gives us.** No page of ours uses the theorem yet.

**What it does not touch.** If all fixed points are nondegenerate, their number is at least the sum of the rational Betti numbers, on every closed symplectic manifold. This is a theorem (Fukaya and Ono; Liu and Tian; Ruan). The paper says that such bounds have another hypothesis and are compatible with this example.
