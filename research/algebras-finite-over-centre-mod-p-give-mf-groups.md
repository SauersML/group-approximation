---
rg: 2
id: algebras-finite-over-centre-mod-p-give-mf-groups
kind: claim
title: "Matrix groups over Weyl algebras, enveloping algebras of finite-dimensional Lie algebras, quantum tori and quantum cluster algebras are locally residually finite, hence MF"
---

**ESTABLISHED.** Proof: `algebras-finite-over-centre-mod-p-give-mf-groups-proof`.

Call a ring *locally residually finite* if in each finitely generated subring the two-sided ideals of finite index have intersection 0.

**Theorem.**
1. Let `R` be a countable, locally residually finite ring with 1. Then for every `n` each finitely generated subgroup of `GL_n(R)` is residually finite. So `GL_n(R)` is MF.
2. The following rings are locally residually finite.
   - (a) Every ring that is a finitely generated module over a central subring. Examples: commutative rings, matrix rings over them, Hecke algebras of finite Coxeter groups.
   - (b) The Weyl algebras `A_m(K)`, for every commutative ring `K`.
   - (c) The enveloping algebra `U(g)` of a finite-dimensional Lie algebra `g` over a field.
   - (d) `U(g ⊗ K[t,1/t])` for such `g` over a field `K`, and `U(W)` for the Witt algebra `W = Der K[t,1/t]`.
   - (e) Quantum tori `x_i x_j = q_ij x_j x_i` with nonzero `q_ij` in a field, and all their subrings. By the quantum Laurent phenomenon (Berenstein and Zelevinsky) quantum cluster algebras are among these subrings.
   - (f) `U_q(sl_2)` over a field, `q^2 ≠ 1`.

**What it is for.** The equation `pq - qp = 1` has no solution by finite matrices over a field of characteristic 0, because of the trace. One could hope that a group of matrices over such an algebra has no matrix imitations, for this reason. The theorem says that this never happens for the algebras in the list: modulo `p` they are finite over their centre and have enough finite quotients. The dead road is `non-mf-via-an-algebra-without-traces`. One case was known here: `weyl-algebra-over-q-is-lef-ring-not-matricial-over-q`.

**What it does not cover.** Hecke algebras of infinite Coxeter groups, `U_q(g)` of higher rank (not checked), and rings with one-sided inverses. Affine Lie algebras with their central element are not covered either, and there the statement is false: if `E` is a finite field of odd characteristic and `L = sl_2 ⊗ E[t,1/t] + Ez` is the affine Lie algebra, then `z` is 0 in every finite quotient ring of `U(L)`. The proof is in the last section of the proof page. Whether matrix groups over this `U(L)` are MF is not known to us.

**Status.** The proof is by an AI agent; a second AI agent has read it and found no error. The ingredients are standard. No search of the literature was made, and we don't claim that the theorem is new.
