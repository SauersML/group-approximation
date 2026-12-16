---
rg: 2
id: catalans-constant-is-irrational
kind: claim
title: "Catalan's constant 1 - 1/9 + 1/25 - 1/49 + ... is irrational (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*Catalan’s constant is irrational*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Catalans-constant-is-irrational-September-24-2026/paper.pdf), 24 September 2026, Theorem 1.1.

**Statement.** The number `G = 1 - 1/3^2 + 1/5^2 - 1/7^2 + ...`, the value at 2 of the L-function of the odd character modulo 4, is irrational.

**The question it answers.** The arithmetic nature of single even values of this L-function. Known was that at least one of its values at 2, 4, 6, 8 and 10 is irrational (Lai and Zhou, after Rivoal and Zudilin and after Zudilin). The paper also notes that Sun has announced a proof of the same statement (preprint of 3 September 2026), and that it uses nothing from it.

**What it gives us.** For lattices in `PSL_2(C)`; the paper itself draws this conclusion in its Section 8. Normalize the curvature to -1.

- The quotient of hyperbolic three-space by `PSL_2(Z[i])` has volume `G/3`.
- Every orientable arithmetic hyperbolic three-orbifold defined over `Q(i)`, that is, with invariant trace field `Q(i)`, has as volume a positive rational multiple of `G`, so an irrational number. Proof, as in the paper: up to conjugacy its group is commensurable with the norm-one group, modulo `±1`, of a maximal order in a quaternion algebra over `Q(i)`. By the volume formula (Voight, *Quaternion Algebras*, Theorem 39.1.13) the
  volume for that group is `G/3` times the product of the numbers `N(p) - 1` over the finite ramified primes `p`. The volumes of commensurable groups have a rational ratio.
- The least volume of an orientable complete hyperbolic three-manifold of finite volume with exactly two cusps is `4G` by a theorem of Agol, so it is irrational too.

**What it leaves open.** The same for volumes of arithmetic hyperbolic three-orbifolds over other imaginary quadratic fields: the paper makes no statement on these.
