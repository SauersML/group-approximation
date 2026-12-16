---
rg: 2
id: artin-complex-contractible-when-coxeter-group-infinite
kind: claim
title: The Artin complex of every finitely generated Artin group with infinite Coxeter group is contractible
distinct_from:
  deligne-connectivity-iff-artin-complex-connectivity: that compares the connectivity of two complexes and says that one conjecture is equivalent to the other; this is the statement itself, now that the conjecture is a theorem.
  artin-k-pi-1-from-contractible-artin-complex: that goes from contractibility of the Artin complex to the K(π,1) property; this is the converse direction, for all Artin groups at once.
---

**ESTABLISHED (2026-12-16)** by `artin-complex-contractible-from-k-pi-1-theorem`. It follows from the K(π,1) theorem of OpenAI, [*Harmonic heights and the Artin K(π,1) conjecture*](https://github.com/openai/math/tree/main/preprints/Harmonic-heights-and-the-Artin-K-pi-1-conjecture-September-23-2026), 23 September 2026 (`artin-group-k-pi-1-conjecture`), and from the comparison of two complexes in
`deligne-connectivity-iff-artin-complex-connectivity`.

**Statement.** Let `A` be the Artin group of a finite Coxeter graph with vertex set `S`, and suppose that its Coxeter group `W` is infinite. The *Artin complex* `Δ(A)` has as vertices the cosets `g A_{S∖{s}}`, for `g ∈ A` and
`s ∈ S`. Finitely many vertices span a simplex when the cosets have a common element. Then `Δ(A)` is contractible.

**What it gives us.**
- The four compact hyperbolic 4-simplex diagrams that are trees, `[5,3,3,3]`, `[4,3,3,5]`, `[5,3,3,5]` and `[5,3,3^{1,1}]`, are cases of it (`compact-hyperbolic-4-simplex-artin-complexes-are-contractible`).
- It is part 2 of `triangle-free-coxeter-diagrams-girth-and-contractible-complex`, also for diagrams with triangles. Part 1 there, about the girth, does not follow.
- The top homology of `Δ(A)` vanishes, so the ideal `⋂_s ZA·(1 − s)` of `artin-complex-top-homology-is-intersection-of-ideals` is zero whenever `W` is infinite.

**What it does not give.** No direct proof: before, contractibility of `Δ(A)` was a way to prove the K(π,1) conjecture (`artin-k-pi-1-from-contractible-artin-complex`), and here the conclusion runs in the other direction.
