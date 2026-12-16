---
rg: 2
id: full-group-algebra-avoids-nuclear-ultrapowers
kind: claim
title: "The full C*-algebra of a finitely presented residually finite group embeds unitally in no norm ultrapower of a nuclear C*-algebra (OpenAI)"
---

**ESTABLISHED by citation (2026-12-16).** This is a theorem of OpenAI and not a result of this repository:
OpenAI, [*An explicit obstruction to nuclear norm-ultrapower embeddings*](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/An-explicit-obstruction-to-nuclear-norm-ultrapower-embeddings-September-23-2026/paper.pdf), 23 September 2026, Theorem 1.1.

**Statement.** Let `G = Z[1/2]^3 ⋊ (SL_3(Z) × Z)`, where `(M, k)` acts on `v` as `2^k M v`. Let `B` be a nonzero unital nuclear C*-algebra and `ω` a free ultrafilter on the positive
integers. Then there is no unital embedding of the full group C*-algebra `C*(G)` into the norm ultrapower `B^ω`. In particular there is none into `O_2^ω`, where `O_2` is the Cuntz algebra.

That `G` is finitely presented and residually finite is not part of the theorem. Both are explained in `pinke-group-not-stable-in-finite-actions`, which is about the same group.

**The question it answers.** Kirchberg's question whether every separable C*-algebra embeds into an ultrapower of `O_2`. The answer is no.

**What it gives us.**
-  The property that `C*(G)` embeds unitally into `O_2^ω` sees more than finite models do. `G` is residually finite, so finite groups and matrices approximate it as a group, and still its full
  C*-algebra does not embed unitally into an ultrapower of any nuclear algebra. Such an embedding must keep the norm of every element of the group algebra, and this norm is a
  supremum over all unitary representations of `G`.
- *Follows from an older result:* `C*(G)` is not MF, that is, it embeds into no quotient of a product `∏ M_{n_k}` of matrix algebras by the sequences that tend to zero in norm. So it is not quasidiagonal and not residually finite-dimensional either, although `G` is residually finite.
  Proof: `C*(G)` contains an element `v` with `v*v = 1` and `vv* ≠ 1` (Sauers; Eckhardt; the paper cites both, its references 13 and 4). In a quotient as above this is impossible: for square matrices `v_k* v_k` and `v_k v_k*` have the same eigenvalues, so if one of them tends to 1 in norm, the other does too. If an embedding does not send 1 to 1, first cut down by projections that lift the image of 1.
  The theorem above says more: `O_2^ω` contains such elements `v` as well, so this fact alone does not exclude an embedding into `O_2^ω`, as the paper points out.
- `G` itself is MF, because it is residually finite. But known groups that are not MF are built from groups of this type; the paper cites that work (its references 4 and 13). So one group configuration obstructs two different kinds of
  approximation.
- Consequences in the paper (Corollary 6.1): no nuclear or exact unital C*-algebra is existentially closed, and embeddability into `O_2^ω` is not preserved by crossed products with `Z`.

**What it leaves open.** For which groups `C*(G)` does embed into `O_2^ω`. For countable amenable `G` it does, because `C*(G)` is then nuclear and embeds into `O_2` itself. For free groups
of finite rank it does too, because their full C*-algebra is residually finite-dimensional (Choi).
