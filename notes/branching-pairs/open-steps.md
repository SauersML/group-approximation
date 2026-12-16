# Branching pairs: what is not proved or not reviewed (2026-12-15)

Nothing in this note is a claim of the graph. Proved statements are in `research/branching-kazhdan-pairs-are-not-hyperlinear.md` and the nodes it names.

## 1. The input of the tracial half is unchecked in this lane

`kazhdan-commutants-are-internal` is Theorem B of arXiv:2609.37761v2. Two fresh referees began on sections 2 to 4 of that paper and were stopped by a usage limit before any verdict. Both had finished a first pass without an objection. That is not a
verification. Sections 5 and 6 (reconstruction, deduction of the main results) were not started.

## 2. A second proof, from the prediction argument for 2V (hand derivation, not reviewed, not written out)

Let `(A,D)` be a branching pair with finite generating sets, and `E_A(v)^2 = Σ_s |sv - v|^2`. Condition (K): there are `u_k in G` and probability measures `ν_k` on `A`, `ν'_k` on `D` with finite support such that `u_k D u_k^(-1) ≤ D`, `u_k^(-1) A u_k ≤ A`, and in every
unitary representation of `G`, `E_A(u_k ν_k v) ≤ ρ_k E_A(v)` and `E_D(u_k^(-1) ν'_k v) ≤ ρ_k E_D(v)` with `ρ_k → 0`.
- Property (T) of `A` and `D` gives (K) with `u_k = 1`. For 2V, (K) is the smoothing lemma of the direct argument.
- Expected statement: (K) and the group-free statement behind the 2V argument (no `Rooms` with fixed separation in any matrix algebra, being formalised) imply that `A` and `D` become abelian in every tracial matrix model.
- This would list exactly what the 2V argument uses: the incidences of a branching pair, and (K). It would also make the tracial half independent of item 1.

## 3. Few relators (not landed)

A finitely presented group that is not hyperlinear embeds in every universal finitely presented group. A paper at hexagonmath.org (2610.00278v1, Theorem 1.1) states one with 2 generators and 13 relators; Chiodo--Hill, arXiv:1610.00977, Theorem 9.2, a universal finitely presented torsion-free
group with 8 generators and 26 relators. Each would then be not hyperlinear. The proofs of these two theorems were not checked, and the finitely presented nonhyperlinear input still has to be linked.

## 4. Open here

- Is there a finitely presented residually finite Kazhdan group that contains its square? It would make both vertex groups of the amalgam finitely presented and residually finite.
- Does the tracial criterion hold with one-sided inclusions for `x_1, x_2, x_1^(-1)x_2` and two-sided ones for `y`?
- Is there a version with finitely many relations and explicit constants, as small cancellation would need?
