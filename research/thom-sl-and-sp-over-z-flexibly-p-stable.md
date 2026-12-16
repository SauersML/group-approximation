---
rg: 2
id: thom-sl-and-sp-over-z-flexibly-p-stable
kind: claim
title: SL(d,Z) for d >= 6 and Sp(2g,Z) for g >= 5 are flexibly stable in permutations (Thom, unrefereed preprint)
distinct_from:
  sl3z-is-flexibly-permutation-stable: that is the case d = 3, which is open and outside the range of this theorem.
  sln-z-flexibly-hs-stable: that is stability in the normalized Hilbert--Schmidt norm for unitary matrices; this is stability in the normalized Hamming distance for permutations.
  sp2g-z-flexibly-hs-stable: that is the Hilbert--Schmidt question for symplectic lattices; this is the permutation theorem.
---
**Trust.** Andreas Thom, *Permutation stability of the integral special linear group and applications*, arXiv:2612.24298v1, submitted
15 December 2026. The preprint was hours old when it was imported and is not refereed. Everything that depends on this node inherits that.
The argument also leans on other recent preprints (Alekseev--Thom, Burton--Juschenko, Kun, Kun--Thom), and the author reports using ChatGPT in
developing the proof. One agent, `ref-thom-1`, read Sections 1.1 to 5.2 on 2026-12-15 and found no error, taking the cited theorems as given. Later readings by other AI agents, which
also cover some of the cited theorems, are recorded in `notes/ga-open/thom-2612-24298-proof-check.md`; they found no gap in this paper either. The theorem of Becker and Chapman
used in the last step is proved for finite groups in `finite-groups-are-uniformly-flexibly-stable`. None of this is peer review.

**Statement (Theorem A).** (i) `SL(d,Z)` is flexibly P-stable for `d ≥ 6`. (ii) `Sp(2g,Z)` is flexibly P-stable for `g ≥ 5`.

*Flexibly P-stable* means: for every sequence of maps `σ_n : G -> Sym(X_n)`, `X_n` finite, with
`d(σ_n(gh), σ_n(g)σ_n(h)) -> 0` for all `g, h` in the normalized Hamming distance, there are finite `Y_n ⊇ X_n` with `|Y_n|/|X_n| -> 1` and
homomorphisms `τ_n : G -> Sym(Y_n)` with `d(σ_n(g), τ_n(g)) -> 0` for every `g`, where `σ_n(g)` is extended by the identity.

**Consequences stated there.** `PSL(d,Z)` is flexibly P-stable for `d ≥ 6`, and its Bowen--Burton mod 2 HNN extensions and their
index-two amalgams are nonsofic (Corollary B).

**Not covered.** `SL(d,Z)` for `d = 3, 4, 5` and `Sp(2g,Z)` for `g = 2, 3, 4`. The section "Work in preparation" announces `d ≥ 4` and `g ≥ 3`,
without proof. The cases `SL(3,Z)` and `Sp(4,Z)` are not announced.

**Consequences for commensurable groups and for pictures without labels.** The theorem passes to all groups commensurable with these groups (`flexible-p-stability-is-virtual-for-kazhdan-groups`). It describes the finite graphs that look like a Cayley graph of such a group at almost all places, without labels: `finite-pictures-of-sl6z-are-arithmetic`.
