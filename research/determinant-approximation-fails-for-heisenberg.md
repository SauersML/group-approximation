---
rg: 2
id: determinant-approximation-fails-for-heisenberg
kind: claim
title: Determinant approximation fails for the Heisenberg group; the element 1 - 2a + 2b has determinant 2 and its congruence quotients stay at most 5^(1/3) (Kammeyer)
distinct_from:
  determinant-conjecture-counterexample-exists: that asks for one determinant below one; here every determinant is at least one, and only the convergence along finite quotients fails.
  fk-transfer-needs-uniform-log-integrability: that says what extra tail condition makes determinants converge; this is an integral group-ring element over a nilpotent group where they do not converge.
  determinant-conjecture-holds-for-sofic-groups: that is the lower bound one for sofic groups, which the Heisenberg group satisfies; this shows that finite approximations need not compute the determinant.
artifacts:
  - https://arxiv.org/abs/2609.15567
---
**ESTABLISHED (literature import)** by `determinant-approximation-fails-for-heisenberg-citation`. The theorem is due to
H. Kammeyer.

**Statement.** Let `H = H_3(Z)` be the discrete Heisenberg group, with `a = I + E_12` and `b = I + E_23`. Let `H_i` be the
kernel of `H_3(Z) -> H_3(Z/3^i)`. For `f = 1 - 2a + 2b` in `Z[H]`, with `f_i` its image in `Z[H/H_i]`, the
Fuglede–Kadison determinants satisfy

    limsup_i det_(H/H_i)(f_i) <= 5^(1/3) < 2 = det_H(f).

Over the finite group `Q = H/H_i` the determinant is `|det_C(f_i)|^(1/|Q|)`, for `f_i` acting on `C[Q]`.

So the determinant approximation conjecture is false, even for `1 x 1` matrices over the integral group ring of a residually
finite nilpotent group of class two. That conjecture says that for a matrix over `Q[G]` the determinants over `G/G_i`
converge to the one over `G`, for every chain of finite-index normal subgroups `G_i` with trivial intersection. According to
Kammeyer it grew out of Question 13.52 of Lück's *L^2-Invariants*, which asks whether determinants can be approximated.

**What this does not say.**

- It does not touch the lower bound `det >= 1`. The Heisenberg group is amenable, so it satisfies the determinant conjecture.
- Lück approximation of `L^2`-Betti numbers is not affected.
- Convergence still holds when the logarithmic tails are uniformly integrable (`fk-transfer-needs-uniform-log-integrability`).
  So that condition fails for `f` along the chain `H_i`. Section 4 of the source also proves this directly.
