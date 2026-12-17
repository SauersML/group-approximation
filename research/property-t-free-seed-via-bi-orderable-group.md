---
rg: 2
id: property-t-free-seed-via-bi-orderable-group
kind: route
title: The finitely presented bi-orderable group that is not MF is a torsion-free seed, and no Kazhdan group occurs in its proof
target: property-t-free-torsion-free-fp-non-mf-seed
requires:
  - fp-bi-orderable-group-that-is-not-mf
---

Let `H` and `c` be the group and the element of `fp-bi-orderable-group-that-is-not-mf`.

1. `H` is finitely presented. This is part of the theorem.
2. `H` is torsion-free. Let `<` be an order of `H` that is invariant under multiplication from both sides, and let `h > 1`. Then `h^(n+1) > h^n` for all `n`, so `h^n > 1` for all `n >= 1`. For `h < 1` use `h^-1`.
3. `H` is not MF, and `1 != c in Rad_MF(H)`. A homomorphism from `H` to the unitary group of a norm-matrix corona is given by unitary matrices `g^` with `||g^ h^ - (gh)^|| -> 0` for all `g, h in H`. The theorem says that `||c^ - 1|| -> 0` for all of them. So `c` is in the kernel of each such homomorphism.

**What the proof uses.** The question asks for a proof without Property `(T)`, Kazhdan subgroups, Kazhdan projections or Kazhdan transport. All pages on which the theorem rests were read for this.

- `fp-bi-orderable-group-that-is-not-mf-proof`: standard facts on Thompson's group `F` (finite presentation, transitivity on finite sets of dyadic points, `F'` is perfect), HNN extensions, a central extension, and the order of Magnus on free groups.
- `thompson-f-is-bi-orderable-proof`: slopes at the first point that is moved.
- `cheap-copies-and-doubled-switch-are-not-mf-proof`: averages of finitely many words, and a count of dimensions in a space of finite matrices. It requires no other page. The theorem is also proved in Lean 4 without assumptions (see its claim page).

None of the four things excluded by the question occurs in them. QED

**Status.** The deduction is three lines. It rests on the theorem quoted, which was proved by AI agents and read by AI agents. No human expert has read it.
