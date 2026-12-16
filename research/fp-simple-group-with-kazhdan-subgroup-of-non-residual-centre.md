---
rg: 2
id: fp-simple-group-with-kazhdan-subgroup-of-non-residual-centre
kind: claim
title: Some finitely presented simple group has a finitely generated Kazhdan subgroup with infinitely many central elements that die in every finite quotient
distinct_from:
  central-kazhdan-residual-separator-for-boone-higman: that is the separator theorem whose open side this is; this is the existence statement that Boone–Higman forces and that would kill the separator.
  deligne-lattice-satisfies-boone-higman: that asks for Deligne's lattice specifically; this asks for any Kazhdan group with non-residual centre in any finitely presented simple group, which is weaker.
  fp-simple-nonexact-group: that is the existence of a non-exact finitely presented simple group; this is a different predicted monster, witnessed by Kazhdan central extensions rather than expanders.
---

**ESTABLISHED (2026-12-15)** through `fp-simple-kazhdan-non-residual-centre-via-brin-groups`. The host is the Brin group `(n+1)V`, for every `n` such that `nV` has property (T), and the subgroup is the group of locally constant integer-valued maps on the Cantor cube, extended by `nV`. Sauer and Schesler, arXiv:2610.09524 (a preprint), Theorem 1.1, prove (T) for all large `n` and give no bound. By `brin-all-finite-tapes-kazhdan`, a result of this repository that no human expert has checked, every `n ≥ 2` will do. So the class `P_Z` does not separate Boone–Higman. The notes below predate this.

**A second source.** This also follows from the Boone–Higman conjecture (`boone-higman-conjecture`), by `fp-simple-kazhdan-non-residual-centre-via-boone-higman`: embed Deligne's lattice. The conjecture rests on the authors' proof in an unrefereed OpenAI preprint of 23 September 2026. That proof was checked here by AI referees only, and we have not built the authors' Lean proof. The example in `(n+1)V` is explicit and does not use that preprint.

**Statement.** There is a finitely presented simple group `S` and a finitely generated subgroup `K ≤ S` with property (T) such that `Z(K) ∩ R_fin(K)` is infinite. Here `R_fin(K)` is the intersection of the finite-index subgroups of `K`.

**Why it mattered (before 2026-12-15).** If it were false, the class `P_Z` would separate and Boone–Higman would be false, with the finitely presented decidable group `St_N(R_L)` as a witness. If it is true through a construction, the construction is a host of rank at least 2, since every rank-one cone host satisfies the opposite (item 4 there).

**Routes, each on main as an open gate:**
- finite presentation of the finitely generated simple commutator subgroup of the Lagrangian Brin–Thompson group, which contains Deligne's lattice (`deligne-lattice-in-fg-simple-lagrangian-brin-thompson-group`);
- a finitely presented simple overgroup of `St_N(R_L)`, which is the GL_n(Q) Steinberg route;
- the rigid-SFT master route (board/SYNTHESIS.md) with `Λ₀ ⊇ Γ~` or `Λ₀ = St_N(R_L)`.

## Lesson for general BH

Before 2026-12-15 this was the smallest structural object separating the known hosts from a universal one. The Brin groups `NV` with `N` large have it. Building it was a concrete intermediate milestone toward Boone–Higman. The example does not prove any new case of the conjecture. What it adds is an explicit group inside a known host.
