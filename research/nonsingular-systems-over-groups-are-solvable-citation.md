---
rg: 2
id: nonsingular-systems-over-groups-are-solvable-citation
kind: route
title: Citation of the OpenAI preprint on nonsingular systems, with an outline of its proof
target: nonsingular-systems-over-groups-are-solvable
requires: []
---

**Source.** OpenAI, *Nonsingular systems of equations over arbitrary groups*, 5 October 2026, 16 pages,
https://raw.githubusercontent.com/openai/math/main/preprints/Nonsingular-systems-of-equations-over-arbitrary-groups-October-5-2026/nonsingular-systems-over-arbitrary-groups.pdf
This is an **unrefereed preprint**. The repository says that its manuscripts were produced by an unnamed
internal OpenAI model; it names no human author for this one. The
proof is theirs; nothing here is new.

**Statement used.** Theorem 1: let `G` be any group, `1 <= m <= n`, and `w_1, ..., w_m` in `G * F_n`. If the
exponent-sum matrix has row rank `m` over `Q`, then `G -> (G * F_n)/<<w_1, ..., w_m>>` is injective.
Remark 5.1: the same holds for arbitrary sets of unknowns and equations whose exponent rows are linearly
independent over `Q`. Together they are the target claim, with the same hypotheses.

**How far it was read.** All 16 pages were read on 2026-12-15 by the author of this route, by `ga-audit`
(`notes/ga-audit-2026-12-15.md`) and by a fresh reviewer (see the review of this route). The classical inputs
(cohomology of `U(d)`, Poincare duality, the trace on the group von Neumann algebra) were taken as known.

**Outline of the proof.**

1. *Fixed spaces (Theorem 2).* Let `B` be an integer matrix of row rank `r`, and let `F_j(X)` be the block
   diagonal matrix with blocks `X_i^(+-1)`, `X_i` in `U(k_i)`, with signed block counts `b_ij`, times a fixed
   unitary `P_j`. Then some `X` has `sum_j dim ker(F_j(X) - 1) >= sum_i k_i`. The set of unitaries in `U(d)`
   that fix an `l`-plane pointwise carries a class of degree `l^2` whose leading term is a nonzero multiple of
   `e_1 ... e_l`. The product of the pulled-back classes over all `j` has top degree on `prod U(k_i)`. Its
   coefficient is, up to sign, the product of those multiples and of nested minors of `B`, chosen nonzero.
2. *Phase (Section 3).* For a unitary matrix `U` over the group von Neumann algebra of `G` put
   `l(U) = tau(h(U))`, with the unnormalized trace (`tau(I_d) = d`), where `h(e^(2 pi i t))` is the fractional part of `t`. Then `l >= 0`, `l(U) = 0` only for `U = 1`, and
   `l(UV) <= l(U) + l(V)`. The phase of a weighted cyclic shift of length `a` is `(a-1)/2` plus the phase of
   the product around the cycle.
3. *Planar surfaces (Proposition 4.1).* Take a connected planar surface made of disks that read `w_i^(+-1)`,
   with bands that pair every letter exactly once with the same unknown of opposite sign. If all boundary words but one are trivial in `G`, then so is the last.
   Row independence gives equal numbers `k_i` of positive and negative disks of type `i`. With `K = sum k_i`
   and `b` bands, step 1 bounds the phase of one unitary above by `3b/2 - K`. Auxiliary scalar phases
   `epsilon` are put on the boundary circles. Reading the unitary along the boundary and using the Euler
   characteristic gives, as `epsilon -> 0`, the value `3b/2 - K` plus the phase of the inverse of the last
   boundary word. So that phase is 0.
4. *Conclusion (Section 5).* An element `g` of `G` in the normal closure bounds a disk with holes that read
   the relators. Level arcs of the circle coordinates give the bands. Filling the components from the
   innermost outwards extends the loop of `g` over a disk in a space with fundamental group `G`, so `g = 1`.

**Formal checks (reported, not rerun).** Bartholdi, Ionin, Kuzminskiy and Mikhailov (arXiv:2612.22493,
14 December 2026) report a Lean 4 proof of their result. By its README it includes only the case they need, as many equations as
unknowns with exponent matrix the identity. OpenAI's
own Lean statement (https://github.com/openai/math/blob/main/lean/docs/256.md) belongs to its earlier
preprint *The Kervaire theorem for groups* and covers only one unknown and one equation with exponent
sum 1 or -1.
