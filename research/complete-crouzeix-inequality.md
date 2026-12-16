---
rg: 2
id: complete-crouzeix-inequality
kind: claim
title: "A polynomial of a matrix is at most twice as large as the polynomial on the numerical range, also with matrix coefficients (OpenAI)"
distinct_from:
  complete-crouzeix-theorem-holds: "that is the general theorem, for every bounded operator on a Hilbert space; this is the case of matrices, with a second and direct proof."
---
**ESTABLISHED (literature import)** by `complete-crouzeix-inequality-via-openai`. The theorem is due to
OpenAI, [*A direct proof of the complete Crouzeix inequality*](https://github.com/openai/math/tree/main/preprints/A-direct-proof-of-the-complete-Crouzeix-inequality-September-26-2026), 26 September 2026.

The general form, for every bounded operator on a complex Hilbert space, is `complete-crouzeix-theorem-holds`, from a companion paper of 23 September 2026. This page is the special case of matrices
(`complete-crouzeix-inequality-from-the-general-theorem`). What the paper cited here adds is a direct proof for matrices.

**In plain words.** To know how large `p(A)` can be for a matrix `A`, the eigenvalues are not enough. The numerical range, the set
of all `<Au, u>` with `u` a unit vector, is enough: `p(A)` is never more than twice as large as `p` gets there.

**Statement.** Let `A` be a complex `n x n` matrix with numerical range `W(A)`, and `P(z) = B_0 + B_1 z + ... + B_d z^d` a
polynomial with complex `m x m` matrices as coefficients. Put `P[A]` for the sum of the `A^k (x) B_k`. Then

```text
||P[A]||  <=  2 max over z in W(A) of ||P(z)||,
```

for all `n`, `m`, `d`, and no constant smaller than `2` works for all of them. The same holds for every
bounded operator on a complex Hilbert space, see `complete-crouzeix-theorem-holds`.

**History, as told in the paper.** Crouzeix asked the scalar question in 2004 and proved the constant 11.08 in 2007; Crouzeix and
Palencia proved `1 + sqrt(2)`; both also with matrix coefficients. Scalar proofs of the constant `2` in recent work of others are
cited there (Jin; Lorist and Schwenninger; Luo). With matrix coefficients the constant `2` was known for matrices `A` of size two
(Badea, Crouzeix and Delyon) and of size at most three (Ahag, Czyz and Virtanen).

**What it gives us.** A bound for elements of group rings that are not self-adjoint. Let `x` be in `C[G]` and let `pi` be a unitary
representation of `G`. Then `||p(pi(x))||` is at most twice the maximum of `|p|` on the closure of the numerical range of `pi(x)`,
and the same with matrix coefficients. If the numerical range lies in a disc of radius `r` around `0`, then `||pi(x)^k|| <= 2 r^k`
(this special case is classical, by Berger's power inequality for the numerical radius). For infinite-dimensional representations one can use the general
form, or reduce to matrices: for a vector `v` and `p` of degree `d` compress the operator `T` to the span of `v, Tv, ..., T^d v`.
This does not change `p(T)v`, and the numerical range does not grow. With matrix coefficients take finitely many vectors `v`.
