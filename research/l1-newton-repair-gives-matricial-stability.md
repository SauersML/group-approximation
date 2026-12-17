---
rg: 2
id: l1-newton-repair-gives-matricial-stability
kind: claim
title: "If the linearized relators of a finitely presented group are solved by a formula with l^1 bounds, every near-representation is near a true one of the same size, with a linear rate in the operator norm"
---

**Setting.** `G = <S | R>` with `S` and `R` finite, `G = F/N`. `J` is the `R × S` matrix over `Z[G]` of the Fox derivatives `∂r/∂s`. A finite set `I` of identities among the relators, each a product of conjugates of relators and their inverses that is 1 in `F`, gives an `I × R` matrix `B` over `Z[G]` with `BJ = 0`.

**Hypothesis (H).** There are matrices `D`, `E` over `R[G]` such that `JD + EB = 1 - Q`, where each row of `Q` has `l^1` norm at most `1/2`.

**Theorem.** If (H) holds, there are constants `C` and `ε_0 > 0` such that for all `n` and all `u` in `U(n)^S` with `ε = max ||r(u) - 1|| ≤ ε_0` (operator norm) there is a representation of `G` in `U(n)` that differs from `u` by at most `Cε` on each generator.

**Consequence.** If moreover `G` is not trivial and has no nontrivial finite-dimensional unitary representation, then `G` is not MF. No property (T) and no spectral gap is used. But no such group exists: the groups with (H) are exactly the virtually free ones (`l1-newton-groups-are-virtually-free`), and these are residually finite.

**Example.** `C_2 * C_3 = <a, b | a^2, b^3>` satisfies (H) with `Q = 0` and `D = diag((1+a)/4, (1+b+b^2)/9)`.

**Status.** Proof in `l1-newton-repair-gives-matricial-stability-proof`, by an AI agent on 17 December 2026. Two other AI agents read every step and found no error. No human expert has read it. We don't claim that it is new.
