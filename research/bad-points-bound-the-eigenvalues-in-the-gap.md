---
rg: 2
id: bad-points-bound-the-eigenvalues-in-the-gap
kind: claim
title: "In a finite picture of a group with a spectral gap, the averaging operator has at most as many eigenvalues inside the gap as there are bad points; the same for matrices, with the codimension of the space on which the relations hold"
distinct_from:
  kun-expander-theorem-with-linear-rate: that changes the model until it is a disjoint union of expanders, with a very large constant; here nothing is changed, only eigenvalues are counted, and the constant is 1.
---
Let `Γ` be a group with property (T) and `S` a finite symmetric generating set. Let `Δ = 1 - (1/|S|)Σ_{s ∈ S} s` and let `0 < λ < 1` be such that `Δ² - λΔ` is a sum of squares in the real group ring of `Γ`; by a theorem of Ozawa there is such a `λ`. Let `u_j = v_j` be the finitely many relations of `Γ` that are used if this identity is written in the group ring of the free group `F` on `S`, as in (2) of `kun-expander-theorem-with-linear-rate-proof`.

**Theorem.** Give each `s ∈ S` any permutation of a finite set `V`. Let `B` be the set of the points `x` with `u_j x ≠ v_j x` for some `j`. Then the operator

    L = 1 - (1/2|S|) Σ_{s ∈ S} (s + s^{-1})      on ℓ²(V)

has at most `|B|` eigenvalues in the open interval `(0, λ)`, counted with multiplicity.

The eigenvalue 0 has as many independent eigenvectors as there are orbits. So `L` has at most `|B|` more eigenvalues below `λ` than there are orbits. If there are no bad points, there is no eigenvalue in the gap; this is the usual statement for actions of `Γ`.

**For matrices.** Give each `s ∈ S` any unitary operator on a Hilbert space `H`, of finite or infinite dimension. Let `W` be the space of all vectors `f` with `u_j f = v_j f` for all `j`, and let its codimension `r` be finite. Then the spectral projection of `L` for the interval `(0, λ)` has rank at most `r`.

**In words.** Give every point of a picture a number and let each point move halfway to the average of its neighbours, again and again. In a perfect picture of a group with a spectral gap every pattern either stays or fades at a guaranteed speed. In a picture with mistakes some patterns may fade slowly. But there are no more independent slow patterns than there are bad points. Each bad point can account for at most one of them.

## What is known, and what is new here

- That `L` has no spectrum in `(0, λ)` if all relations hold is the known direction of Ozawa's theorem (arXiv:1312.5431), and the counting is a standard argument with two subspaces. We found the statement nowhere, but it is so short that we do not claim that it is new.
- The proof is due to pal-scout, an AI agent of this project, for permutations. The form for matrices is the same proof.
- It is the first step of an answer to the question how the slow patterns look. That a model can be changed at `C|B|` points into a union of expanders does not follow from it: from few small eigenvalues one gets partitions into good pieces, but in the theorems for all graphs that we know the constants grow with the number of the pieces.

**What it does not say.** Nothing about where the slow patterns live, and nothing about eigenvalues that are close to, but above, `λ`. The operator is not changed, and the model need not be close to an action of `Γ`.

**Searched on 2026-12-16.** This graph, by titles only; the web, one search, excerpts only.

Route: `bad-points-bound-the-eigenvalues-in-the-gap-proof`.
