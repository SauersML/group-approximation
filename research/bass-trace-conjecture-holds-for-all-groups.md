---
rg: 2
id: bass-trace-conjecture-holds-for-all-groups
kind: claim
title: "For every group G the trace of a finitely generated projective module over C[G] lives on classes of finite order, and over Z[G] on the class of 1 (OpenAI)"
---
**ESTABLISHED (literature import)** by `bass-trace-conjecture-holds-for-all-groups-via-openai`. The theorem is due to
OpenAI, [*The Bass trace conjecture and the characteristic-zero Kaplansky idempotent conjecture*](https://github.com/openai/math/tree/main/preprints/The-Bass-trace-conjecture-for-complex-group-rings-September-24-2026), 24 September 2026.

**In plain words.** A projective module over a group ring has a "rank" that is not one number but a number for each conjugacy
class of the group. Bass asked whether most of these numbers are always zero. They are, for every group.

**Statement.** Let `G` be any discrete group and `HS_G` the Hattori--Stallings trace.
1. *Complex form.* For every `x` in `K_0(C[G])` and every `g` in `G` of infinite order, the coefficient of `HS_G(x)` at the
   conjugacy class of `g` is `0`.
2. *Integral form (the classical Bass conjecture).* For every `x` in `K_0(Z[G])` the trace `HS_G(x)` is supported on the class
   of `1`. In particular the augmentation trace and the identity coefficient agree on `K_0(Z[G])` (the weak Bass conjecture).
3. *Torsion-free groups.* If `G` is torsion-free and `e` is an idempotent matrix over `C[G]`, then its canonical trace (the
   coefficient of `1` in the sum of the diagonal entries) equals the rank of the complex matrix that `e` becomes under the
   augmentation. So the canonical trace maps `K_0(C[G])` onto `Z`.

**What it gives us.**
- The test groups in `weak-bass-fixed-two-generator-all-group-tester`, `weak-bass-fixed-two-generator-torsion-free-tester`,
  `classical-bass-fixed-two-generator-testers` and item 6 or 7 of the two master testers pass their Bass tests.
- `kaplansky-idempotent-conjecture-characteristic-zero`: no idempotents other than `0` and `1` for torsion-free groups.
- A projection of non-integral trace in `M_n(C*_r(G))`, with `G` torsion-free, is never equivalent to an idempotent matrix
  over `C[G]`. So the counterexample in `kadison-kaplansky-counterexample-exists` is a purely analytic one.

**Not said.** Nothing about positive characteristic; there the idempotent conjecture is false
(`direct-finiteness-fails-in-every-positive-char`). In part 1 the coefficients at nontrivial classes of finite order can be
nonzero, already for finite groups.
