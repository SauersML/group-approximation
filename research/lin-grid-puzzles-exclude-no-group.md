---
rg: 2
id: lin-grid-puzzles-exclude-no-group
kind: claim
title: "Lin's theorem on almost commuting matrices holds with one constant in all finite von Neumann algebras, so puzzles on the common grid of two matrices exclude no group"
---

**ESTABLISHED**, from a theorem of Kachkovskiy and Safarov. Proof: `lin-grid-puzzles-exclude-no-group-proof`.

**The idea that this closes.** Two almost commuting Hermitian matrices are close to two commuting ones (H. Lin), uniformly in the size `n`. So they have a common finite grid of points in the plane. One could hope that the relations of a group colour or move these points in a way that a planar puzzle forbids: Sperner's lemma, Hex, a parity count, a tiling.

**Proposition 1.** There is a constant `C'` such that for every finite von Neumann algebra `M` and all self-adjoint `X, Y` in `M` that do not commute, there are commuting self-adjoint `X', Y'` in `M`, both with finite spectrum, with `||X - X'|| + ||Y - Y'|| ≤ C' ||[X,Y]||^(1/2)`.

**Proposition 2.** Let `R` be a finite set of words in the free group `F`, `w` a word and `d > 0`. Suppose that for every finite von Neumann algebra `M` with a faithful normal tracial state, every homomorphism `f: F -> U(M)` with `||f(r) - 1|| ≤ d` for all `r` in `R` has `||f(w) - 1|| < √2`. Then `w` is trivial in the group `<F | R>`.

**So** an argument that uses only Lin's theorem for pairs of self-adjoint elements at a uniform price, norm estimates, functional calculus, comparison of projections by relative rank, and finite combinatorics on the points of the grid can only kill words that are trivial already. This is a statement about a list of permitted steps, not about all proofs that mention Lin.

**What it leaves open.** Steps that use the size `n` itself or a smallest rank. Two unitaries or three Hermitian matrices, where Lin's statement is false (for the unitaries by D. Voiculescu; quoted from memory). See also `one-price-holds-in-all-finite-von-neumann-algebras`.

**Status.** Proof by an AI agent, read line by line by a second one, who found no error. No human expert has read it. Two web searches. Proposition 1 is not claimed as new.
