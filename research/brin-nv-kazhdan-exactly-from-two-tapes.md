---
rg: 2
id: brin-nv-kazhdan-exactly-from-two-tapes
kind: claim
title: "Brin's group nV has property (T) exactly for n at least two; with a direct proof that Thompson's group V does not have it"
artifacts:
  - GroupApproximation/BrinKazhdan/OneTape.lean
  - GroupApproximation/BrinKazhdan/Commensurated.lean
  - GroupApproximation/BrinKazhdan/PropertyT.lean
---

**Status (2026-12-16).** Proved in Lean 4, with nothing assumed: `hasPropertyT_brinV_iff (n : ℕ) (hn : 1 ≤ n) : HasPropertyT (brinV n) ↔ 2 ≤ n`. An AI agent who did not write the files compared this statement with the texts of Brin and of Sauer and Schesler, and the theorem of part 1 with the paper of Robertson and Steger; it did not check the proofs. No human expert has reviewed this.

**Statement.** Let `n >= 1`. Brin's group `nV` has property (T) if and only if `n >= 2`. The case `n >= 2` is `brin-all-finite-tapes-kazhdan`. The case `n = 1` says that Thompson's group `V = 1V` does not have property (T).

**Known before.** The case `n = 1` follows from a theorem of D. S. Farley (*Proper isometric actions of Thompson's groups on Hilbert space*, Int. Math. Res. Not. 2003, no. 45, 2409-2414; corrigendum 2023, no. 3, 2698-2700): `V` has the Haagerup property, and an infinite discrete group with this property does not have property (T). Farley's papers were not opened for this page. A. Brothier and V. F. R. Jones, *On the Haagerup and Kazhdan properties of R. Thompson's groups* ([arXiv:1805.02177](https://arxiv.org/abs/1805.02177), J. Group Theory 22 (2019), 795-807, Section 2), prove directly that `V` does not have property (T), by a unitary representation with almost invariant vectors and no nonzero invariant vector. The proof below is another one and puts together two known pieces.
- The action and the set in part 2 are those of B. Hughes, *Local similarities and the Haagerup property* ([arXiv:0804.0610](https://arxiv.org/abs/0804.0610), Definition 5.1 and Section 6), who calls this a zipper action and finds the idea in Farley's paper. Hughes shows more, that the action is proper.
- Part 1 is one direction of Theorem 2.1 of G. Robertson and T. Steger, *Negative definite kernels and a dynamical characterization of property (T) for countable groups* ([arXiv:1302.5789](https://arxiv.org/abs/1302.5789), 1998), for the counting measure. There it comes from the theorem of Delorme and Guichardet; here the representation is written down. Y. Cornulier ([arXiv:1302.5982](https://arxiv.org/abs/1302.5982)) treats the case of the counting measure under the name Property FW.

**1. Sets moved by finitely many points** (`HasPropertyT.exists_ncard_symmDiff_le`). Let a group `G` with property (T) act on a set `X`, and let `A` be a subset such that `gA Δ A` is finite for every `g`. Then the number of points of `gA Δ A` is bounded, over all `g`.
- Let `0 < c < 1` and choose `t > 0` with `c^2 (1 + t^2) = 1`. Take an orthonormal basis `b_U`, one vector for each finite subset `U` of `X`. For a finite set `S` put `v_S = c^|S|` times the sum of `t^|U| b_U` over all `U` in `S`. Then `<v_S, v_T> = c^(|S| + |T|) (1 + t^2)^|S ∩ T| = c^|S Δ T|`.
- For a set `B` that differs from `A` in finitely many points let `w_B` be the vector of `B Δ A`. Then `<w_B, w_C> = c^|B Δ C|`. The group permutes these sets `B` and keeps the numbers `|B Δ C|`, and the vectors span a dense subspace. So there is a unitary representation with `g w_B = w_(gB)`.
- In it `|g w_A - w_A|^2 = 2 - 2 c^|gA Δ A|`. For `c` close to 1 the elements of a Kazhdan set move `w_A` as little as we want. By property (T) the vector `w_A` is then close to an invariant vector, so every `g` moves it by at most 1. Hence `c^|gA Δ A| >= 1/2` for all `g`.

**2. The action of `V`** (`finite_symmDiff_fill`). `V` acts on all maps from the Cantor set to itself, by composition. Let `A` be the set of the maps `x -> px` that put a finite word `p` in front of a sequence. An element `g` of `V` replaces prefixes on every brick with a long enough word, so it sends `x -> px` to a map of the same kind for all but finitely many `p`; the same holds for the inverse of `g`. So `gA Δ A` is finite.

**3. The number is not bounded** (`comp_notMem`). Let `g` exchange the brick of the word `0...0`, with `m + 1` letters, and the brick of the word `1`. For `1 <= k <= m` let `p` be the word of `k` letters 0. Then `g` sends `p000...` to a sequence that begins with 1, and fixes `p111...`, which begins with 0. A map `x -> qx` whose first letter depends on `x` has `q` empty, so it is the identity; but this one sends `111...` to a sequence that begins with 0. So these `m` maps leave `A`. By part 1, `V` does not have property (T).

**Why two tapes are different.** For `n >= 2` infinitely many addresses have a short word on one tape, so the second step breaks down: an element of `nV` can change the set of the maps `x -> px` in infinitely many points. It has to break down, since these groups have property (T).
